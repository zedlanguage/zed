//! Forward-pass reverse-mode AD translators for structured control flow
//! (`Gamma`, `ElseHandle`) and iterative VJP function/pullback type lowering.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ElseArm, IdSpan, NodeId, RegionId, RegionKind, ValueId};

use super::cotan::{cotan_type_for, packed_tuple_type};
use super::ctrl::{FwdRegionState, RegionJob, VjpState};

/// Computes the pullback closure type `Function { params: [dOut...], results: [dIn_packed] }`.
#[must_use]
pub(crate) fn pullback_fn_type(
    orig_in_tys: &[ZirType],
    orig_out_tys: &[ZirType],
    may_kink: bool,
    nd: Option<SymId>,
) -> ZirType {
    let params: Vec<ZirType> = orig_out_tys
        .iter()
        .map(|t| cotan_type_for(t, may_kink, nd))
        .collect();
    let in_ctys: Vec<ZirType> = orig_in_tys
        .iter()
        .map(|t| cotan_type_for(t, may_kink, nd))
        .collect();
    ZirType::Function {
        params,
        results: vec![packed_tuple_type(&in_ctys)],
    }
}

/// Iteratively rewrites any `ZirType::Function` occurring inside a primal type
/// into its VJP pullback-returning function type `(P...) -> Tuple([R_packed, pb])`
/// (zero native recursion).
#[must_use]
pub(crate) fn vjp_primal_zir_type(ty: &ZirType, may_kink: bool, nd: Option<SymId>) -> ZirType {
    enum Frame<'a> {
        Enter(&'a ZirType),
        Tuple(usize),
        Record(Vec<SymId>),
        Array,
        Func(usize, usize),
    }
    let mut frames = vec![Frame::Enter(ty)];
    let mut vals: Vec<ZirType> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Enter(cur) => match cur {
                ZirType::Tuple(es) => {
                    frames.push(Frame::Tuple(es.len()));
                    for e in es.iter().rev() {
                        frames.push(Frame::Enter(e));
                    }
                }
                ZirType::Record(fs) => {
                    let names: Vec<SymId> = fs.iter().map(|(k, _)| *k).collect();
                    frames.push(Frame::Record(names));
                    for (_, t) in fs.iter().rev() {
                        frames.push(Frame::Enter(t));
                    }
                }
                ZirType::Array(e) => {
                    frames.push(Frame::Array);
                    frames.push(Frame::Enter(e));
                }
                ZirType::Function { params, results } => {
                    frames.push(Frame::Func(params.len(), results.len()));
                    for r in results.iter().rev() {
                        frames.push(Frame::Enter(r));
                    }
                    for p in params.iter().rev() {
                        frames.push(Frame::Enter(p));
                    }
                }
                other => vals.push(other.clone()),
            },
            Frame::Tuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems = vals.split_off(start);
                vals.push(ZirType::Tuple(elems));
            }
            Frame::Record(names) => {
                let start = vals.len().saturating_sub(names.len());
                let tys = vals.split_off(start);
                vals.push(ZirType::Record(names.into_iter().zip(tys).collect()));
            }
            Frame::Array => {
                let e = vals.pop().unwrap_or(ZirType::Unit);
                vals.push(ZirType::Array(Box::new(e)));
            }
            Frame::Func(np, nr) => {
                let r_start = vals.len().saturating_sub(nr);
                let orig_res = vals.split_off(r_start);
                let p_start = vals.len().saturating_sub(np);
                let orig_params = vals.split_off(p_start);
                let pb_ty = pullback_fn_type(&orig_params, &orig_res, may_kink, nd);
                let res_packed = packed_tuple_type(&orig_res);
                vals.push(ZirType::Function {
                    params: orig_params,
                    results: vec![ZirType::Tuple(vec![res_packed, pb_ty])],
                });
            }
        }
    }
    vals.pop().unwrap_or(ZirType::Unit)
}

/// Forward pass for `Gamma`: each branch returns `[p_out..., pb_j]`.
pub(crate) fn fwd_gamma(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let Some((&orig_sel, orig_fwd)) = inputs.split_first() else {
        st.builder
            .latch_err(crate::ad_jvp::JvpError::MalformedOperand {
                node: nid,
                reason: "Gamma missing predicate input",
            });
        return;
    };
    let p_sel = fwd.primal(orig_sel);
    let orig_brs = st.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let nd = st.config.not_diff_atom();
    let fwd_vals: Vec<ValueId> = orig_fwd.iter().map(|&v| fwd.primal(v)).collect();
    let fwd_orig_tys: Vec<ZirType> = orig_fwd.iter().map(|&v| st.orig_ty(v)).collect();
    let fwd_specs: Vec<ParamSpec> = fwd_orig_tys
        .iter()
        .map(|t| ParamSpec::typed(None, vjp_primal_zir_type(t, st.slice_has_kinks, nd)))
        .collect();
    let out_orig_tys: Vec<ZirType> = outputs.iter().map(|&v| st.orig_ty(v)).collect();
    let pb_ty = pullback_fn_type(&fwd_orig_tys, &out_orig_tys, st.slice_has_kinks, nd);

    let mut dst_brs = Vec::with_capacity(orig_brs.len());
    for orig_br in orig_brs {
        let (dst_br, br_params) = st
            .builder
            .create_region(RegionKind::GammaBranch, &fwd_specs);
        dst_brs.push(dst_br);
        st.worklist.push(RegionJob::FwdWithPullback {
            orig_rid: orig_br,
            dst_rid: dst_br,
            dst_params: br_params,
            param_offset: 0,
            pack_result_tuple: false,
            pb_in_tys: fwd_orig_tys.clone(),
            pb_out_tys: out_orig_tys.clone(),
        });
    }
    let mut out_facts: Vec<EdgeFact> = out_orig_tys
        .iter()
        .map(|t| EdgeFact::typed(vjp_primal_zir_type(t, st.slice_has_kinks, nd)))
        .collect();
    out_facts.push(EdgeFact::typed(pb_ty));

    let g_outs = st
        .builder
        .emit_gamma(fwd.dst_rid, p_sel, &fwd_vals, &dst_brs, &out_facts, span);
    record_fwd_outs_and_pb(st, fwd, nid, outputs, &g_outs);
}

/// Forward pass for `ElseHandle`: body & every handler arm return `[p_out..., pb]`.
#[expect(clippy::too_many_arguments, reason = "else_handle forward emitter")]
pub(crate) fn fwd_else_handle(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let orig_arms = st.src.else_arms(arms).unwrap_or(&[]).to_vec();
    let nd = st.config.not_diff_atom();
    let fwd_vals: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    let fwd_orig_tys: Vec<ZirType> = inputs.iter().map(|&v| st.orig_ty(v)).collect();
    let fwd_specs: Vec<ParamSpec> = fwd_orig_tys
        .iter()
        .map(|t| ParamSpec::typed(None, vjp_primal_zir_type(t, st.slice_has_kinks, nd)))
        .collect();
    let out_orig_tys: Vec<ZirType> = outputs.iter().map(|&v| st.orig_ty(v)).collect();
    let pb_ty = pullback_fn_type(&fwd_orig_tys, &out_orig_tys, st.slice_has_kinks, nd);

    let (dst_body, body_p) = st.builder.create_region(RegionKind::ElseBody, &fwd_specs);
    st.worklist.push(RegionJob::FwdWithPullback {
        orig_rid: body,
        dst_rid: dst_body,
        dst_params: body_p,
        param_offset: 0,
        pack_result_tuple: false,
        pb_in_tys: fwd_orig_tys.clone(),
        pb_out_tys: out_orig_tys.clone(),
    });
    let mut dst_arms = Vec::with_capacity(orig_arms.len());
    for arm in orig_arms {
        let h_rid = alloc_else_handler(
            st,
            arm.handler,
            ZirType::Atom(Some(arm.atom)),
            &fwd_specs,
            &fwd_orig_tys,
            &out_orig_tys,
        );
        dst_arms.push(ElseArm {
            atom: arm.atom,
            handler: h_rid,
        });
    }
    let dst_default = default_arm.map(|def_rid| {
        alloc_else_handler(
            st,
            def_rid,
            ZirType::Atom(None),
            &fwd_specs,
            &fwd_orig_tys,
            &out_orig_tys,
        )
    });
    let mut out_facts: Vec<EdgeFact> = out_orig_tys
        .iter()
        .map(|t| EdgeFact::typed(vjp_primal_zir_type(t, st.slice_has_kinks, nd)))
        .collect();
    out_facts.push(EdgeFact::typed(pb_ty));
    let outs = st.builder.emit_else_handle(
        fwd.dst_rid,
        dst_body,
        &dst_arms,
        dst_default,
        &fwd_vals,
        &out_facts,
        span,
    );
    record_fwd_outs_and_pb(st, fwd, nid, outputs, &outs);
}

fn alloc_else_handler(
    st: &mut VjpState<'_>,
    orig_handler: RegionId,
    atom_ty: ZirType,
    fwd_specs: &[ParamSpec],
    fwd_orig_tys: &[ZirType],
    out_orig_tys: &[ZirType],
) -> RegionId {
    let mut h_specs = Vec::with_capacity(1 + fwd_specs.len());
    h_specs.push(ParamSpec::typed(None, atom_ty));
    h_specs.extend(fwd_specs.iter().cloned());
    let (dst_h, h_params) = st.builder.create_region(RegionKind::ElseHandler, &h_specs);
    st.worklist.push(RegionJob::FwdWithPullback {
        orig_rid: orig_handler,
        dst_rid: dst_h,
        dst_params: h_params,
        param_offset: 1,
        pack_result_tuple: false,
        pb_in_tys: fwd_orig_tys.to_vec(),
        pb_out_tys: out_orig_tys.to_vec(),
    });
    dst_h
}

/// Records emitted forward outputs `[p_0..p_{q-1}, pb]` into `fwd`.
pub(crate) fn record_fwd_outs_and_pb(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    outputs: &[ValueId],
    emitted: &[ValueId],
) {
    let q = outputs.len();
    for (&ov, &pv) in outputs.iter().zip(emitted.iter().take(q)) {
        fwd.record_primal(st, ov, pv);
    }
    if let Some(&pb_val) = emitted.get(q) {
        fwd.node_pullbacks.insert(nid, pb_val);
    }
}
