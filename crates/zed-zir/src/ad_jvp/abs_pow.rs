//! Dual-number rules for `Abs` (4-case IEEE/kink handling) and shared kink emitter.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, PrimOp, RegionId, RegionKind, ValueId};

use super::arith::require_diff_tan;
use super::carrier::{ScalarCarrier, TangentVal, attach_not_diff_atom, join_scalar_tangent_ty};
use super::ctrl::JvpState;
use super::zero::materialize_tangent;
use super::{JvpError, JvpKinkPolicy};

/// Emits dual-number `Abs(x)` preserving IEEE `NaN` propagation and `#notDifferentiable` at `x == 0`.
pub(crate) fn emit_abs_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_x] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Abs expects 1 input");
    let (px, tx, tx_ty) = st.lookup_dual(orig_x, orig_nid);
    require_diff_tan(tx, orig_nid)?;
    let base_ty = carrier.to_zir_type();
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Abs, &[px], base_ty.clone(), span);
    let dx = materialize_tangent(&mut st.builder, jvp_rid, tx, &tx_ty, span);
    let out_ty = abs_out_tangent_ty(st, carrier, &tx_ty);
    st.stats.kinks_guarded += 1;

    let zero = st
        .builder
        .emit_const_ty(jvp_rid, carrier.zero_const(), base_ty.clone(), span);
    let is_pos = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Gt, &[px, zero], ZirType::Bool, span);
    let fwd_specs = [
        ParamSpec::typed(None, base_ty),
        ParamSpec::typed(None, tx_ty.clone()),
    ];
    let (br_nonpos, nonpos_p) = st
        .builder
        .create_region(RegionKind::GammaBranch, &fwd_specs);
    let (br_pos, pos_p) = st
        .builder
        .create_region(RegionKind::GammaBranch, &fwd_specs);
    let [nonpos_x, nonpos_dx] = st
        .builder
        .expect_n(&nonpos_p, orig_nid, "Abs branch params");
    let [_, pos_dx] = st.builder.expect_n(&pos_p, orig_nid, "Abs branch params");
    st.builder.set_region_results(br_pos, &[pos_dx]);
    let nonpos_res = emit_abs_nonpos_branch(
        st, br_nonpos, orig_nid, carrier, nonpos_x, nonpos_dx, &tx_ty, &out_ty, span,
    );
    st.builder.set_region_results(br_nonpos, &[nonpos_res]);
    let outs = st.builder.emit_gamma(
        jvp_rid,
        is_pos,
        &[px, dx],
        &[br_nonpos, br_pos],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    let [dy] = st.builder.expect_n(&outs, orig_nid, "Abs gamma output");
    Ok((py, TangentVal::Val(dy), out_ty))
}

fn abs_out_tangent_ty(st: &JvpState<'_>, carrier: ScalarCarrier, tx_ty: &ZirType) -> ZirType {
    match st.config.kink_policy {
        JvpKinkPolicy::NotDifferentiableAtom(sym) => {
            attach_not_diff_atom(carrier.to_zir_type(), Some(sym))
        }
        JvpKinkPolicy::ZeroSubgradient => {
            join_scalar_tangent_ty(carrier, Some(tx_ty), None, st.config.not_diff_atom())
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "nested abs branch helper builds x < 0 / x == 0 / NaN dispatch"
)]
fn emit_abs_nonpos_branch(
    st: &mut JvpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    px: ValueId,
    dx: ValueId,
    dx_ty: &ZirType,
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
        ParamSpec::typed(None, dx_ty.clone()),
    ];
    let (br_zn, zn_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_neg, neg_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [zn_x, zn_dx] = st
        .builder
        .expect_n(&zn_p, orig_nid, "Abs inner branch params");
    let [_, neg_dx_in] = st
        .builder
        .expect_n(&neg_p, orig_nid, "Abs inner branch params");
    let neg_dx = st
        .builder
        .emit_prim_ty(br_neg, PrimOp::Neg, &[neg_dx_in], out_ty.clone(), span);
    st.builder.set_region_results(br_neg, &[neg_dx]);
    let zn_res = emit_kink_or_nan_branch(
        st, br_zn, orig_nid, carrier, zn_x, zn_dx, dx_ty, out_ty, span,
    );
    st.builder.set_region_results(br_zn, &[zn_res]);
    let outs = st.builder.emit_gamma(
        parent,
        is_neg,
        &[px, dx],
        &[br_zn, br_neg],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    outs.first().copied().unwrap_or(dx)
}

#[expect(
    clippy::too_many_arguments,
    reason = "kink-or-NaN leaf distinguishes x == 0 from IEEE NaN"
)]
fn emit_kink_or_nan_branch(
    st: &mut JvpState<'_>,
    parent: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    px: ValueId,
    dx: ValueId,
    dx_ty: &ZirType,
    out_ty: &ZirType,
    span: Span,
) -> ValueId {
    if !carrier.is_float() {
        return emit_kink_value(st, parent, carrier, out_ty, span);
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
        ParamSpec::typed(None, dx_ty.clone()),
    ];
    let (br_nan, nan_p) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let (br_zero, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let [nan_x, nan_dx] = st
        .builder
        .expect_n(&nan_p, orig_nid, "Abs NaN branch params");
    let nan_val =
        st.builder
            .emit_prim_ty(br_nan, PrimOp::Add, &[nan_x, nan_dx], out_ty.clone(), span);
    st.builder.set_region_results(br_nan, &[nan_val]);
    let kink = emit_kink_value(st, br_zero, carrier, out_ty, span);
    st.builder.set_region_results(br_zero, &[kink]);
    let outs = st.builder.emit_gamma(
        parent,
        is_zero,
        &[px, dx],
        &[br_nan, br_zero],
        &[EdgeFact::typed(out_ty.clone())],
        span,
    );
    outs.first().copied().unwrap_or(dx)
}

/// Emits either `#notDifferentiable` or scalar `0` according to `config.kink_policy`.
pub(crate) fn emit_kink_value(
    st: &mut JvpState<'_>,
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
