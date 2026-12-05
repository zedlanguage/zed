//! Kink-aware, IEEE-`NaN`-preserving forward-mode JVP emitters for `min` and `max`.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{NodeId, PrimOp, RegionId, RegionKind, ValueId};

use super::JvpKinkPolicy;
use super::abs_pow::emit_kink_value;
use super::carrier::{ScalarCarrier, TangentVal, attach_not_diff_atom, join_scalar_tangent_ty};
use super::ctrl::JvpState;
use super::zero::materialize_tangent;

/// Emits 3-way `Gamma` dual `min(a, b)` or `max(a, b)` with tie kink and `NaN` handling.
#[expect(
    clippy::too_many_arguments,
    reason = "min/max dual emitter builds 3-way tie-kink and NaN-preserving Gamma tree"
)]
pub(crate) fn emit_minmax_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    tangents: &[TangentVal],
    tan_tys: &[ZirType],
    is_max: bool,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [pa, pb] = st
        .builder
        .expect_n(primals, orig_nid, "min/max expects 2 primals");
    let ta = tangents.first().copied().unwrap_or(TangentVal::Zero);
    let tb = tangents.get(1).copied().unwrap_or(TangentVal::Zero);
    let ta_ty = tan_tys.first().cloned().unwrap_or(ZirType::Unit);
    let tb_ty = tan_tys.get(1).cloned().unwrap_or(ZirType::Unit);
    let base_ty = carrier.to_zir_type();
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, &ta_ty, span);
    let db = materialize_tangent(&mut st.builder, jvp_rid, tb, &tb_ty, span);
    let dy_ty = minmax_dy_ty(st, carrier, &ta_ty, &tb_ty);
    st.stats.kinks_guarded += 1;

    let cmp_op = if is_max { PrimOp::Gt } else { PrimOp::Lt };
    let a_wins = st
        .builder
        .emit_prim_ty(jvp_rid, cmp_op, &[pa, pb], ZirType::Bool, span);
    let specs = minmax_specs(&base_ty, &ta_ty, &tb_ty);
    let (br_other, other_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_a, a_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [a_pa, _, a_da, _] = st.builder.expect_n(&a_p, orig_nid, "min/max win params");
    st.builder.set_region_results(br_a, &[a_pa, a_da]);
    let (other_py, other_dy) = emit_minmax_else_branch(
        st, br_other, orig_nid, carrier, &other_p, cmp_op, &ta_ty, &tb_ty, &dy_ty, span,
    );
    st.builder
        .set_region_results(br_other, &[other_py, other_dy]);

    let outs = st.builder.emit_gamma(
        jvp_rid,
        a_wins,
        &[pa, pb, da, db],
        &[br_other, br_a],
        &[EdgeFact::typed(base_ty), EdgeFact::typed(dy_ty.clone())],
        span,
    );
    let [py, dy] = st
        .builder
        .expect_n(&outs, orig_nid, "min/max gamma outputs");
    (py, TangentVal::Val(dy), dy_ty)
}

fn minmax_dy_ty(
    st: &JvpState<'_>,
    carrier: ScalarCarrier,
    ta_ty: &ZirType,
    tb_ty: &ZirType,
) -> ZirType {
    match st.config.kink_policy {
        JvpKinkPolicy::NotDifferentiableAtom(sym) => {
            attach_not_diff_atom(carrier.to_zir_type(), Some(sym))
        }
        JvpKinkPolicy::ZeroSubgradient => {
            join_scalar_tangent_ty(carrier, Some(ta_ty), Some(tb_ty), st.config.not_diff_atom())
        }
    }
}

fn minmax_specs(base_ty: &ZirType, ta_ty: &ZirType, tb_ty: &ZirType) -> [ParamSpec; 4] {
    [
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, ta_ty.clone()),
        ParamSpec::typed(None, tb_ty.clone()),
    ]
}

#[expect(
    clippy::too_many_arguments,
    reason = "min/max secondary branch distinguishes b-wins, tie kink, and NaN"
)]
fn emit_minmax_else_branch(
    st: &mut JvpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    params: &[ValueId],
    cmp_op: PrimOp,
    ta_ty: &ZirType,
    tb_ty: &ZirType,
    dy_ty: &ZirType,
    span: Span,
) -> (ValueId, ValueId) {
    let [pa, pb, da, db] = st.builder.expect_n(params, orig_nid, "min/max else params");
    let base_ty = carrier.to_zir_type();
    let b_wins = st
        .builder
        .emit_prim_ty(parent, cmp_op, &[pb, pa], ZirType::Bool, span);
    let specs = minmax_specs(&base_ty, ta_ty, tb_ty);
    let (br_tn, tn_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_b, b_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [_, b_pb, _, b_db] = st.builder.expect_n(&b_p, orig_nid, "min/max b-wins params");
    st.builder.set_region_results(br_b, &[b_pb, b_db]);
    let (tn_py, tn_dy) = emit_minmax_tie_or_nan(
        st, br_tn, orig_nid, carrier, &tn_p, ta_ty, tb_ty, dy_ty, span,
    );
    st.builder.set_region_results(br_tn, &[tn_py, tn_dy]);
    let outs = st.builder.emit_gamma(
        parent,
        b_wins,
        &[pa, pb, da, db],
        &[br_tn, br_b],
        &[EdgeFact::typed(base_ty), EdgeFact::typed(dy_ty.clone())],
        span,
    );
    let [py, dy] = st
        .builder
        .expect_n(&outs, orig_nid, "min/max inner gamma outputs");
    (py, dy)
}

#[expect(
    clippy::too_many_arguments,
    reason = "tie-or-NaN leaf for min/max distinguishes a == b kink from IEEE NaN"
)]
fn emit_minmax_tie_or_nan(
    st: &mut JvpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    params: &[ValueId],
    ta_ty: &ZirType,
    tb_ty: &ZirType,
    dy_ty: &ZirType,
    span: Span,
) -> (ValueId, ValueId) {
    let [pa, pb, da, db] = st.builder.expect_n(params, orig_nid, "min/max tie params");
    if !carrier.is_float() {
        return (pa, emit_kink_value(st, parent, carrier, dy_ty, span));
    }
    let base_ty = carrier.to_zir_type();
    let is_tie = st
        .builder
        .emit_prim_ty(parent, PrimOp::Eq, &[pa, pb], ZirType::Bool, span);
    let specs = minmax_specs(&base_ty, ta_ty, tb_ty);
    let (br_nan, nan_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_tie, tie_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);

    let (nan_py, nan_dy) = emit_minmax_nan_arm(st, br_nan, orig_nid, &nan_p, &base_ty, dy_ty, span);
    st.builder.set_region_results(br_nan, &[nan_py, nan_dy]);

    let [tie_a, _, _, _] = st
        .builder
        .expect_n(&tie_p, orig_nid, "min/max tie arm params");
    let kink = emit_kink_value(st, br_tie, carrier, dy_ty, span);
    st.builder.set_region_results(br_tie, &[tie_a, kink]);

    let outs = st.builder.emit_gamma(
        parent,
        is_tie,
        &[pa, pb, da, db],
        &[br_nan, br_tie],
        &[EdgeFact::typed(base_ty), EdgeFact::typed(dy_ty.clone())],
        span,
    );
    let [py, dy] = st
        .builder
        .expect_n(&outs, orig_nid, "min/max tie-or-NaN gamma outputs");
    (py, dy)
}

fn emit_minmax_nan_arm(
    st: &mut JvpState<'_>,
    br_nan: RegionId,
    orig_nid: NodeId,
    nan_p: &[ValueId],
    base_ty: &ZirType,
    dy_ty: &ZirType,
    span: Span,
) -> (ValueId, ValueId) {
    let [a, b, da, db] = st
        .builder
        .expect_n(nan_p, orig_nid, "min/max NaN branch params");
    let py = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[a, b], base_ty.clone(), span);
    let d1 = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[py, da], dy_ty.clone(), span);
    let dy = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[d1, db], dy_ty.clone(), span);
    (py, dy)
}
