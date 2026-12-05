//! Dual-number closure (`NodeKind::Lambda`) translation for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{NodeId, RegionId, RegionKind, ValueId};

use super::carrier::{
    TangentVal, attach_not_diff_atom, dual_function_zir_type, dualize_primal_zir_type,
    is_differentiable_zir_type, tangent_zir_type, type_has_atom_union,
};
use super::ctrl::{JvpState, RegionDualMode, RegionWorkItem};
use super::zero::materialize_tangent;

struct LambdaCaptures {
    all_caps: Vec<ValueId>,
    cap_p_tys: Vec<ZirType>,
    cap_t_tys: Vec<ZirType>,
}

struct LambdaBodySpecs {
    call_p_tys: Vec<ZirType>,
    call_t_tys: Vec<ZirType>,
    orig_res_tys: Vec<ZirType>,
    specs: Vec<ParamSpec>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "Lambda translator packs dual captures, creates dual body region, and queues worklist"
)]
pub(crate) fn translate_lambda(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    result_count: u32,
    captures: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let [orig_out] = st.builder.expect_n(outputs, nid, "Lambda expects 1 output");
    let caps = collect_lambda_captures(st, jvp_rid, nid, captures, span);
    let may_kink = st.slice_has_kinks
        || st.is_region_kinky(body)
        || caps.cap_t_tys.iter().any(type_has_atom_union);
    let bspecs = build_lambda_body_specs(
        st,
        body,
        param_count as usize,
        &caps.cap_p_tys,
        &caps.cap_t_tys,
        may_kink,
    );
    let (jvp_body, jvp_params) = st.builder.create_region(RegionKind::Lambda, &bspecs.specs);
    bind_lambda_params(
        st,
        body,
        param_count as usize,
        &jvp_params,
        &bspecs.call_p_tys,
        &bspecs.call_t_tys,
        &caps.cap_p_tys,
        &caps.cap_t_tys,
    );

    let dual_fn_ty = dual_function_zir_type(
        &bspecs.call_p_tys,
        &bspecs.orig_res_tys,
        may_kink,
        st.config.not_diff_atom(),
    );
    let jvp_res_count = match result_count {
        0 => 0,
        1 => 1,
        n => n.saturating_mul(2),
    };
    let jvp_lam = st.builder.emit_lambda(
        jvp_rid,
        jvp_body,
        param_count.saturating_mul(2),
        jvp_res_count,
        &caps.all_caps,
        EdgeFact::typed(dual_fn_ty),
        span,
    );
    st.record_dual(orig_out, jvp_lam, TangentVal::Unit, ZirType::Unit);
    st.worklist.push(RegionWorkItem::Dual {
        orig_rid: body,
        jvp_rid: jvp_body,
        mode: RegionDualMode::Lambda {
            orig_param_count: param_count as usize,
            may_kink,
        },
    });
}

fn collect_lambda_captures(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    captures: &[ValueId],
    span: Span,
) -> LambdaCaptures {
    let c = captures.len();
    let mut all_caps = Vec::with_capacity(2 * c);
    let mut t_caps = Vec::with_capacity(c);
    let mut cap_p_tys = Vec::with_capacity(c);
    let mut cap_t_tys = Vec::with_capacity(c);
    let nd_opt = st.config.not_diff_atom();
    for &cap in captures {
        let (p, t, tty) = st.lookup_dual(cap, nid);
        let pty = st.src.edge_fact(cap).map_or(ZirType::Unknown, |f| {
            dualize_primal_zir_type(&f.ty, st.slice_has_kinks, nd_opt)
        });
        let tv = materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span);
        all_caps.push(p);
        t_caps.push(tv);
        cap_p_tys.push(pty);
        cap_t_tys.push(tty);
    }
    all_caps.extend(t_caps);
    LambdaCaptures {
        all_caps,
        cap_p_tys,
        cap_t_tys,
    }
}

fn build_lambda_body_specs(
    st: &JvpState<'_>,
    body: RegionId,
    m: usize,
    cap_p_tys: &[ZirType],
    cap_t_tys: &[ZirType],
    may_kink: bool,
) -> LambdaBodySpecs {
    let nd_opt = st.config.not_diff_atom();
    let (orig_params, orig_results) = st
        .src
        .regions
        .get(body)
        .map_or((&[][..], &[][..]), |r| (&r.params[..], &r.results[..]));
    let mut call_p_tys = Vec::with_capacity(m);
    let mut call_t_tys = Vec::with_capacity(m);
    let mut specs = Vec::with_capacity(2 * m + cap_p_tys.len() + cap_t_tys.len());
    for &pv in orig_params.iter().take(m) {
        let orig_ty = st
            .src
            .edge_fact(pv)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        let pty = dualize_primal_zir_type(&orig_ty, st.slice_has_kinks, nd_opt);
        let mut tty = tangent_zir_type(&orig_ty);
        if may_kink {
            tty = attach_not_diff_atom(tty, nd_opt);
        }
        call_p_tys.push(pty.clone());
        call_t_tys.push(tty);
        specs.push(ParamSpec::typed(None, pty));
    }
    for tty in &call_t_tys {
        specs.push(ParamSpec::typed(None, tty.clone()));
    }
    for pty in cap_p_tys {
        specs.push(ParamSpec::typed(None, pty.clone()));
    }
    for tty in cap_t_tys {
        specs.push(ParamSpec::typed(None, tty.clone()));
    }
    let orig_res_tys: Vec<ZirType> = orig_results
        .iter()
        .map(|&v| {
            st.src.edge_fact(v).map_or(ZirType::Unknown, |f| {
                dualize_primal_zir_type(&f.ty, st.slice_has_kinks, nd_opt)
            })
        })
        .collect();
    LambdaBodySpecs {
        call_p_tys,
        call_t_tys,
        orig_res_tys,
        specs,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda parameter binder maps primal/tangent call params and captured dual params"
)]
fn bind_lambda_params(
    st: &mut JvpState<'_>,
    body: RegionId,
    m: usize,
    jvp_params: &[ValueId],
    call_p_tys: &[ZirType],
    call_t_tys: &[ZirType],
    cap_p_tys: &[ZirType],
    cap_t_tys: &[ZirType],
) {
    let orig_params = st
        .src
        .regions
        .get(body)
        .map(|r| r.params.as_slice())
        .unwrap_or(&[]);
    let c = cap_p_tys.len();
    for ((&orig_pv, &p_vid), (&t_vid, (pty, tty))) in
        orig_params.iter().take(m).zip(jvp_params.iter()).zip(
            jvp_params
                .iter()
                .skip(m)
                .zip(call_p_tys.iter().zip(call_t_tys.iter())),
        )
    {
        let tan = if is_differentiable_zir_type(pty) {
            TangentVal::Val(t_vid)
        } else {
            TangentVal::Unit
        };
        st.record_dual(orig_pv, p_vid, tan, tty.clone());
    }
    for ((&orig_pv, &p_vid), (&t_vid, (pty, tty))) in orig_params
        .iter()
        .skip(m)
        .take(c)
        .zip(jvp_params.iter().skip(2 * m))
        .zip(
            jvp_params
                .iter()
                .skip(2 * m + c)
                .zip(cap_p_tys.iter().zip(cap_t_tys.iter())),
        )
    {
        let tan = if is_differentiable_zir_type(pty) {
            TangentVal::Val(t_vid)
        } else {
            TangentVal::Unit
        };
        st.record_dual(orig_pv, p_vid, tan, tty.clone());
    }
}
