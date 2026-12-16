//! Reverse-mode non-smooth kink rules for `Abs`, `Min`, and `Max` with exact
//! 4-case IEEE `NaN` propagation and `#notDifferentiable` / `ZeroSubgradient`
//! handling (`design/04-05 §9.3`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, attach_not_diff_atom, join_scalar_tangent_ty};
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, PrimOp, RegionId, RegionKind, ValueId};

use super::arith::require_diff_input;
use super::cotan::{CotanMap, CotanVal, can_elide_zero_cotan, materialize_cotan};
use super::ctrl::{RevCtx, VjpState};
use super::{JvpKinkPolicy, VjpError};

/// Emits reverse-mode `Abs(x)` preserving IEEE `NaN` and `#notDifferentiable` at `x == 0`.
#[expect(clippy::too_many_arguments, reason = "abs reverse emitter")]
pub(crate) fn emit_abs_vjp(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    orig_out: ValueId,
    cotans: &mut CotanMap,
    span: Span,
) -> Result<(), VjpError> {
    let [orig_x] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Abs expects 1 input");
    require_diff_input(st, orig_x, orig_nid)?;
    let (u, u_ty) = cotans.get_with_ty(st, orig_out, &carrier.to_zir_type());
    if matches!(u, CotanVal::Unit) || (u == CotanVal::Zero && can_elide_zero_cotan(st, carrier)) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let px = rcx.primal(orig_x);
    let uv = materialize_cotan(&mut st.builder, rcx.rev_rid, u, &u_ty, span);
    let out_ty = kink_out_ty(st, carrier, &u_ty);
    st.stats.kinks_guarded += 1;

    let base_ty = carrier.to_zir_type();
    let zero = st
        .builder
        .emit_const_ty(rcx.rev_rid, carrier.zero_const(), base_ty.clone(), span);
    let is_pos = st
        .builder
        .emit_prim_ty(rcx.rev_rid, PrimOp::Gt, &[px, zero], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_np, np_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_pos, pos_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [np_x, np_u] = st.builder.expect_n(&np_p, orig_nid, "Abs nonpos params");
    let [_, pos_u] = st.builder.expect_n(&pos_p, orig_nid, "Abs pos params");
    st.builder.set_region_results(br_pos, &[pos_u]);
    let np_res = emit_abs_nonpos(
        st, br_np, orig_nid, carrier, np_x, np_u, &u_ty, &out_ty, span,
    );
    st.builder.set_region_results(br_np, &[np_res]);

    let outs = st.builder.emit_gamma(
        rcx.rev_rid,
        is_pos,
        &[px, uv],
        &[br_np, br_pos],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    let [dx] = st.builder.expect_n(&outs, orig_nid, "Abs gamma output");
    cotans.add_contrib(st, rcx.rev_rid, orig_x, CotanVal::Val(dx), out_ty, span);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "abs x < 0 vs x == 0 / NaN branch"
)]
fn emit_abs_nonpos(
    st: &mut VjpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    px: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    out_ty: &ZirType,
    span: Span,
) -> ValueId {
    let base_ty = carrier.to_zir_type();
    let zero = st
        .builder
        .emit_const_ty(parent, carrier.zero_const(), base_ty.clone(), span);
    let is_neg = st
        .builder
        .emit_prim_ty(parent, PrimOp::Lt, &[px, zero], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_zn, zn_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_neg, neg_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [zn_x, zn_u] = st.builder.expect_n(&zn_p, orig_nid, "Abs zn params");
    let [_, neg_u] = st.builder.expect_n(&neg_p, orig_nid, "Abs neg params");
    let neg_v = st
        .builder
        .emit_prim_ty(br_neg, PrimOp::Neg, &[neg_u], out_ty.clone(), span);
    st.builder.set_region_results(br_neg, &[neg_v]);
    let zn_v = emit_abs_zero_or_nan(st, br_zn, orig_nid, carrier, zn_x, zn_u, u_ty, out_ty, span);
    st.builder.set_region_results(br_zn, &[zn_v]);
    let outs = st.builder.emit_gamma(
        parent,
        is_neg,
        &[px, uv],
        &[br_zn, br_neg],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    outs.first().copied().unwrap_or(uv)
}

#[expect(clippy::too_many_arguments, reason = "abs x == 0 vs IEEE NaN leaf")]
fn emit_abs_zero_or_nan(
    st: &mut VjpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    px: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    out_ty: &ZirType,
    span: Span,
) -> ValueId {
    if !carrier.is_float() {
        return emit_kink_val(st, parent, carrier, out_ty, span);
    }
    let base_ty = carrier.to_zir_type();
    let zero = st
        .builder
        .emit_const_ty(parent, carrier.zero_const(), base_ty.clone(), span);
    let is_zero = st
        .builder
        .emit_prim_ty(parent, PrimOp::Eq, &[px, zero], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_nan, nan_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_zero, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [nan_x, nan_u] = st.builder.expect_n(&nan_p, orig_nid, "Abs NaN params");
    let nan_v = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[nan_x, nan_u], out_ty.clone(), span);
    st.builder.set_region_results(br_nan, &[nan_v]);
    let kink_v = emit_kink_val(st, br_zero, carrier, out_ty, span);
    st.builder.set_region_results(br_zero, &[kink_v]);
    let outs = st.builder.emit_gamma(
        parent,
        is_zero,
        &[px, uv],
        &[br_nan, br_zero],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    outs.first().copied().unwrap_or(uv)
}

/// Emits reverse-mode `min(a, b)` / `max(a, b)` routing `(bar_a, bar_b)` with
/// tie `#notDifferentiable` and IEEE `NaN` propagation.
#[expect(clippy::too_many_arguments, reason = "min/max reverse emitter")]
pub(crate) fn emit_minmax_vjp_raw(
    st: &mut VjpState<'_>,
    rev_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    is_max: bool,
    span: Span,
) -> (ValueId, ValueId, ZirType) {
    let base_ty = carrier.to_zir_type();
    let out_ty = kink_out_ty(st, carrier, u_ty);
    st.stats.kinks_guarded += 1;

    let cmp_a = if is_max { PrimOp::Gt } else { PrimOp::Lt };
    let a_wins = st
        .builder
        .emit_prim_ty(rev_rid, cmp_a, &[pa, pb], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_other, o_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_a, a_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [o_pa, o_pb, o_u] = st.builder.expect_n(&o_p, orig_nid, "minmax other params");
    let [_, _, a_u] = st.builder.expect_n(&a_p, orig_nid, "minmax a params");
    let z_b = st
        .builder
        .emit_const_ty(br_a, carrier.zero_const(), out_ty.clone(), span);
    st.builder.set_region_results(br_a, &[a_u, z_b]);

    let (o_da, o_db) = emit_minmax_other(
        st, br_other, orig_nid, carrier, o_pa, o_pb, o_u, u_ty, &out_ty, is_max, span,
    );
    st.builder.set_region_results(br_other, &[o_da, o_db]);

    let out_facts = [
        EdgeFact::typed(out_ty.clone()),
        EdgeFact::typed(out_ty.clone()),
    ];
    let outs = st.builder.emit_gamma(
        rev_rid,
        a_wins,
        &[pa, pb, uv],
        &[br_other, br_a],
        &out_facts,
        span,
    );
    let [da, db] = st.builder.expect_n(&outs, orig_nid, "minmax gamma outputs");
    (da, db, out_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "min/max b-wins vs tie/NaN branch"
)]
fn emit_minmax_other(
    st: &mut VjpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    out_ty: &ZirType,
    is_max: bool,
    span: Span,
) -> (ValueId, ValueId) {
    let base_ty = carrier.to_zir_type();
    let cmp_b = if is_max { PrimOp::Lt } else { PrimOp::Gt };
    let b_wins = st
        .builder
        .emit_prim_ty(parent, cmp_b, &[pa, pb], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_tn, tn_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_b, b_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [tn_pa, tn_pb, tn_u] = st
        .builder
        .expect_n(&tn_p, orig_nid, "minmax tie/nan params");
    let [_, _, b_u] = st.builder.expect_n(&b_p, orig_nid, "minmax b params");
    let z_a = st
        .builder
        .emit_const_ty(br_b, carrier.zero_const(), out_ty.clone(), span);
    st.builder.set_region_results(br_b, &[z_a, b_u]);

    let (t_da, t_db) = emit_minmax_tie_or_nan(
        st, br_tn, orig_nid, carrier, tn_pa, tn_pb, tn_u, u_ty, out_ty, span,
    );
    st.builder.set_region_results(br_tn, &[t_da, t_db]);

    let out_facts = [
        EdgeFact::typed(out_ty.clone()),
        EdgeFact::typed(out_ty.clone()),
    ];
    let outs = st.builder.emit_gamma(
        parent,
        b_wins,
        &[pa, pb, uv],
        &[br_tn, br_b],
        &out_facts,
        span,
    );
    let [da, db] = st.builder.expect_n(&outs, orig_nid, "minmax inner outputs");
    (da, db)
}

#[expect(clippy::too_many_arguments, reason = "min/max tie vs IEEE NaN leaf")]
fn emit_minmax_tie_or_nan(
    st: &mut VjpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    out_ty: &ZirType,
    span: Span,
) -> (ValueId, ValueId) {
    if !carrier.is_float() {
        let ka = emit_kink_val(st, parent, carrier, out_ty, span);
        let kb = emit_kink_val(st, parent, carrier, out_ty, span);
        return (ka, kb);
    }
    let base_ty = carrier.to_zir_type();
    let is_eq = st
        .builder
        .emit_prim_ty(parent, PrimOp::Eq, &[pa, pb], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, u_ty.clone()),
    ];
    let (br_nan, nan_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_tie, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [na, nb, nu] = st.builder.expect_n(&nan_p, orig_nid, "minmax NaN params");
    let ab = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[na, nb], base_ty, span);
    let nan_v = st
        .builder
        .emit_prim_ty(br_nan, PrimOp::Add, &[ab, nu], out_ty.clone(), span);
    st.builder.set_region_results(br_nan, &[nan_v, nan_v]);
    let ka = emit_kink_val(st, br_tie, carrier, out_ty, span);
    let kb = emit_kink_val(st, br_tie, carrier, out_ty, span);
    st.builder.set_region_results(br_tie, &[ka, kb]);

    let out_facts = [
        EdgeFact::typed(out_ty.clone()),
        EdgeFact::typed(out_ty.clone()),
    ];
    let outs = st.builder.emit_gamma(
        parent,
        is_eq,
        &[pa, pb, uv],
        &[br_nan, br_tie],
        &out_facts,
        span,
    );
    let [da, db] = st
        .builder
        .expect_n(&outs, orig_nid, "minmax tie/nan outputs");
    (da, db)
}

fn kink_out_ty(st: &VjpState<'_>, carrier: ScalarCarrier, u_ty: &ZirType) -> ZirType {
    match st.config.kink_policy {
        JvpKinkPolicy::NotDifferentiableAtom(sym) => {
            attach_not_diff_atom(carrier.to_zir_type(), Some(sym))
        }
        JvpKinkPolicy::ZeroSubgradient => {
            join_scalar_tangent_ty(carrier, Some(u_ty), None, st.config.not_diff_atom())
        }
    }
}

fn emit_kink_val(
    st: &mut VjpState<'_>,
    region: RegionId,
    carrier: ScalarCarrier,
    out_ty: &ZirType,
    span: Span,
) -> ValueId {
    match st.config.kink_policy {
        JvpKinkPolicy::NotDifferentiableAtom(sym) => {
            st.builder
                .emit_const_ty(region, ConstVal::Atom(sym), ZirType::Atom(Some(sym)), span)
        }
        JvpKinkPolicy::ZeroSubgradient => {
            st.builder
                .emit_const_ty(region, carrier.zero_const(), out_ty.clone(), span)
        }
    }
}

/// Emits IEEE NaN-propagating primal `min(a, b)` / `max(a, b)`.
#[expect(
    clippy::too_many_arguments,
    reason = "IEEE NaN-propagating primal min/max emitter"
)]
pub(crate) fn emit_primal_minmax(
    st: &mut VjpState<'_>,
    region: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    is_max: bool,
    span: Span,
) -> ValueId {
    let base_ty = carrier.to_zir_type();
    let cmp_a = if is_max { PrimOp::Gt } else { PrimOp::Lt };
    let a_wins = st
        .builder
        .emit_prim_ty(region, cmp_a, &[pa, pb], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, base_ty.clone()),
        ParamSpec::typed(None, base_ty.clone()),
    ];
    let (br_other, o_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_a, a_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_a, &[a_p[0]]);
    if !carrier.is_float() {
        st.builder.set_region_results(br_other, &[o_p[1]]);
    } else {
        let a_eq =
            st.builder
                .emit_prim_ty(br_other, PrimOp::Eq, &[o_p[0], o_p[0]], ZirType::Bool, span);
        let b_eq =
            st.builder
                .emit_prim_ty(br_other, PrimOp::Eq, &[o_p[1], o_p[1]], ZirType::Bool, span);
        let both_ok =
            st.builder
                .emit_prim_ty(br_other, PrimOp::And, &[a_eq, b_eq], ZirType::Bool, span);
        let (br_nan, np) = st.builder.create_region(RegionKind::GammaBranch, &specs);
        let (br_b, bp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
        let nan_v =
            st.builder
                .emit_prim_ty(br_nan, PrimOp::Add, &[np[0], np[1]], base_ty.clone(), span);
        st.builder.set_region_results(br_nan, &[nan_v]);
        st.builder.set_region_results(br_b, &[bp[1]]);
        let o_res = st.builder.emit_gamma(
            br_other,
            both_ok,
            &[o_p[0], o_p[1]],
            &[br_nan, br_b],
            &[EdgeFact::typed(base_ty.clone())],
            span,
        );
        let [ov] = st.builder.expect_n(&o_res, orig_nid, "primal minmax inner");
        st.builder.set_region_results(br_other, &[ov]);
    }
    let outs = st.builder.emit_gamma(
        region,
        a_wins,
        &[pa, pb],
        &[br_other, br_a],
        &[EdgeFact::typed(base_ty)],
        span,
    );
    outs.first().copied().unwrap_or(pa)
}
