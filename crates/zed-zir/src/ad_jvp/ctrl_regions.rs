//! Structured RVSDG control-flow region translators (`Gamma`, `Theta`,
//! `ElseHandle`) for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ElseArm, IdSpan, NodeId, RegionId, RegionKind, ValueId};

use super::JvpError;
use super::carrier::{
    TangentVal, attach_not_diff_atom, dualize_primal_zir_type, is_differentiable_zir_type,
    tangent_zir_type, type_has_atom_union,
};
use super::ctrl::{JvpState, RegionDualMode, RegionWorkItem};
use super::zero::materialize_tangent;

struct ForwardedDuals {
    vals: Vec<ValueId>,
    specs: Vec<ParamSpec>,
    tan_tys: Vec<ZirType>,
}

pub(crate) fn translate_gamma(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let Some((&orig_sel, orig_fwd)) = inputs.split_first() else {
        st.builder.latch_err(JvpError::MalformedOperand {
            node: nid,
            reason: "Gamma missing predicate input",
        });
        return;
    };
    let (p_sel, _, _) = st.lookup_dual(orig_sel, nid);
    let orig_brs = st.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let fwd = collect_forwarded_duals(st, jvp_rid, nid, orig_fwd, span);
    let any_kink = orig_brs.iter().any(|&b| st.is_region_kinky(b))
        || fwd.tan_tys.iter().any(type_has_atom_union);
    let (out_facts, out_tan_tys) = build_paired_out_facts(st, outputs, any_kink);

    let mut jvp_brs = Vec::with_capacity(orig_brs.len());
    for &orig_br in &orig_brs {
        let (jvp_br, br_params) = st
            .builder
            .create_region(RegionKind::GammaBranch, &fwd.specs);
        bind_forwarded_region_params(st, orig_br, &br_params, &fwd.tan_tys, 0);
        jvp_brs.push(jvp_br);
        st.worklist.push(RegionWorkItem::Dual {
            orig_rid: orig_br,
            jvp_rid: jvp_br,
            mode: RegionDualMode::Forwarded {
                out_tan_tys: out_tan_tys.clone(),
            },
        });
    }
    let jvp_outs = st
        .builder
        .emit_gamma(jvp_rid, p_sel, &fwd.vals, &jvp_brs, &out_facts, span);
    record_paired_outputs(st, outputs, &jvp_outs, &out_tan_tys);
}

pub(crate) fn translate_theta(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let k = inputs.len();
    let body_may_kink = st.is_region_kinky(body);
    let mut init_p = Vec::with_capacity(k);
    let mut init_t = Vec::with_capacity(k);
    let mut carried_tan_tys = Vec::with_capacity(k);
    let mut specs = Vec::with_capacity(2 * k);

    for &inp in inputs {
        let (p, t, mut tty) = st.lookup_dual(inp, nid);
        let mut p_fact = st
            .src
            .edge_fact(inp)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        p_fact.ty =
            dualize_primal_zir_type(&p_fact.ty, st.slice_has_kinks, st.config.not_diff_atom());
        if body_may_kink {
            tty = attach_not_diff_atom(tty, st.config.not_diff_atom());
        }
        let tv = materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span);
        init_p.push(p);
        init_t.push(tv);
        specs.push(ParamSpec::new(p_fact));
        carried_tan_tys.push(tty);
    }
    for tty in &carried_tan_tys {
        specs.push(ParamSpec::typed(None, tty.clone()));
    }
    let (jvp_body, body_params) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    bind_forwarded_region_params(st, body, &body_params, &carried_tan_tys, 0);

    let mut all_inits = Vec::with_capacity(2 * k);
    all_inits.extend_from_slice(&init_p);
    all_inits.extend_from_slice(&init_t);
    let out_facts: Vec<EdgeFact> = specs.iter().map(|s| s.fact.clone()).collect();
    let jvp_outs = st
        .builder
        .emit_theta(jvp_rid, jvp_body, &all_inits, &out_facts, span);
    record_paired_outputs(st, outputs, &jvp_outs, &carried_tan_tys);
    st.worklist.push(RegionWorkItem::Dual {
        orig_rid: body,
        jvp_rid: jvp_body,
        mode: RegionDualMode::ThetaBody {
            out_tan_tys: carried_tan_tys,
        },
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle translator builds body, handler arms, default arm, and dual outputs"
)]
pub(crate) fn translate_else_handle(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let orig_arms = st.src.else_arms(arms).unwrap_or(&[]).to_vec();
    let fwd = collect_forwarded_duals(st, jvp_rid, nid, inputs, span);
    let any_kink = st.is_region_kinky(body)
        || orig_arms.iter().any(|a| st.is_region_kinky(a.handler))
        || default_arm.is_some_and(|d| st.is_region_kinky(d))
        || fwd.tan_tys.iter().any(type_has_atom_union);
    let (out_facts, out_tan_tys) = build_paired_out_facts(st, outputs, any_kink);

    let (jvp_body, body_params) = st.builder.create_region(RegionKind::ElseBody, &fwd.specs);
    bind_forwarded_region_params(st, body, &body_params, &fwd.tan_tys, 0);
    st.worklist.push(RegionWorkItem::Dual {
        orig_rid: body,
        jvp_rid: jvp_body,
        mode: RegionDualMode::Forwarded {
            out_tan_tys: out_tan_tys.clone(),
        },
    });

    let mut jvp_arms = Vec::with_capacity(orig_arms.len());
    for arm in &orig_arms {
        let jvp_h = alloc_else_handler(
            st,
            arm.handler,
            ZirType::Atom(Some(arm.atom)),
            &fwd.specs,
            &fwd.tan_tys,
            &out_tan_tys,
        );
        jvp_arms.push(ElseArm {
            atom: arm.atom,
            handler: jvp_h,
        });
    }
    let jvp_default = default_arm.map(|def_rid| {
        alloc_else_handler(
            st,
            def_rid,
            ZirType::Atom(None),
            &fwd.specs,
            &fwd.tan_tys,
            &out_tan_tys,
        )
    });

    let jvp_outs = st.builder.emit_else_handle(
        jvp_rid,
        jvp_body,
        &jvp_arms,
        jvp_default,
        &fwd.vals,
        &out_facts,
        span,
    );
    record_paired_outputs(st, outputs, &jvp_outs, &out_tan_tys);
}

fn alloc_else_handler(
    st: &mut JvpState<'_>,
    orig_handler: RegionId,
    atom_ty: ZirType,
    fwd_specs: &[ParamSpec],
    fwd_tan_tys: &[ZirType],
    out_tan_tys: &[ZirType],
) -> RegionId {
    let mut h_specs = Vec::with_capacity(1 + fwd_specs.len());
    h_specs.push(ParamSpec::typed(None, atom_ty));
    h_specs.extend(fwd_specs.iter().cloned());
    let (jvp_h, h_params) = st.builder.create_region(RegionKind::ElseHandler, &h_specs);
    let orig_params = st
        .src
        .regions
        .get(orig_handler)
        .map(|r| r.params.as_slice())
        .unwrap_or(&[]);
    for (&orig_atom, &jvp_atom) in orig_params.iter().take(1).zip(h_params.iter().take(1)) {
        st.record_dual(orig_atom, jvp_atom, TangentVal::Unit, ZirType::Unit);
    }
    bind_forwarded_region_params(st, orig_handler, &h_params, fwd_tan_tys, 1);
    st.worklist.push(RegionWorkItem::Dual {
        orig_rid: orig_handler,
        jvp_rid: jvp_h,
        mode: RegionDualMode::ElseHandler {
            out_tan_tys: out_tan_tys.to_vec(),
        },
    });
    jvp_h
}

fn build_paired_out_facts(
    st: &JvpState<'_>,
    outputs: &[ValueId],
    any_kink: bool,
) -> (Vec<EdgeFact>, Vec<ZirType>) {
    let mut out_facts = Vec::with_capacity(outputs.len() * 2);
    let mut out_tan_tys = Vec::with_capacity(outputs.len());
    for &ov in outputs {
        let mut fact = st
            .src
            .edge_fact(ov)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        fact.ty = dualize_primal_zir_type(&fact.ty, st.slice_has_kinks, st.config.not_diff_atom());
        out_facts.push(fact);
    }
    for &ov in outputs {
        let orig_ty = st
            .src
            .edge_fact(ov)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        let mut tty = tangent_zir_type(&orig_ty);
        if any_kink {
            tty = attach_not_diff_atom(tty, st.config.not_diff_atom());
        }
        out_tan_tys.push(tty.clone());
        out_facts.push(EdgeFact::typed(tty));
    }
    (out_facts, out_tan_tys)
}

fn collect_forwarded_duals(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    orig_fwd: &[ValueId],
    span: Span,
) -> ForwardedDuals {
    let k = orig_fwd.len();
    let mut vals = Vec::with_capacity(2 * k);
    let mut specs = Vec::with_capacity(2 * k);
    let mut t_vals = Vec::with_capacity(k);
    let mut tan_tys = Vec::with_capacity(k);
    for &inp in orig_fwd {
        let (p, t, tty) = st.lookup_dual(inp, nid);
        let mut p_fact = st
            .src
            .edge_fact(inp)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        p_fact.ty =
            dualize_primal_zir_type(&p_fact.ty, st.slice_has_kinks, st.config.not_diff_atom());
        let tv = materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span);
        vals.push(p);
        t_vals.push(tv);
        specs.push(ParamSpec::new(p_fact));
        tan_tys.push(tty);
    }
    vals.extend(t_vals);
    for tty in &tan_tys {
        specs.push(ParamSpec::typed(None, tty.clone()));
    }
    ForwardedDuals {
        vals,
        specs,
        tan_tys,
    }
}

fn bind_forwarded_region_params(
    st: &mut JvpState<'_>,
    orig_rid: RegionId,
    jvp_params: &[ValueId],
    tan_tys: &[ZirType],
    offset: usize,
) {
    let orig_params = st
        .src
        .regions
        .get(orig_rid)
        .map(|r| r.params.as_slice())
        .unwrap_or(&[]);
    let k = tan_tys.len();
    for ((&orig_pv, &p_vid), (&t_vid, tty)) in orig_params
        .iter()
        .skip(offset)
        .take(k)
        .zip(jvp_params.iter().skip(offset))
        .zip(jvp_params.iter().skip(offset + k).zip(tan_tys.iter()))
    {
        let orig_ty = st
            .src
            .edge_fact(orig_pv)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        let tan = if is_differentiable_zir_type(&orig_ty) {
            TangentVal::Val(t_vid)
        } else {
            TangentVal::Unit
        };
        st.record_dual(orig_pv, p_vid, tan, tty.clone());
    }
}

fn record_paired_outputs(
    st: &mut JvpState<'_>,
    orig_outputs: &[ValueId],
    jvp_outputs: &[ValueId],
    tan_tys: &[ZirType],
) {
    let r = orig_outputs.len();
    for ((&ov, &py), (&dy, tty)) in orig_outputs
        .iter()
        .zip(jvp_outputs.iter())
        .zip(jvp_outputs.iter().skip(r).zip(tan_tys.iter()))
    {
        let orig_ty = st
            .src
            .edge_fact(ov)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        let tval = if is_differentiable_zir_type(&orig_ty) {
            TangentVal::Val(dy)
        } else {
            TangentVal::Unit
        };
        st.record_dual(ov, py, tval, tty.clone());
    }
}
