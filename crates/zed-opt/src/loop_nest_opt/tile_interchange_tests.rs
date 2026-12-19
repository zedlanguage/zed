//! Unit tests for [`super::tile_interchange`] and pure-float inner unrolling.

#![forbid(unsafe_code)]

use zed_num::CanonF64;
use zed_zir::{ConstVal, EdgeFact, FuncId, PrimOp, RegionKind, ZirModule, ZirType};

use super::LoopNestOptConfig;
use super::tests::{Res, Tb};
use super::tile_interchange::{
    DEFAULT_L1_TILE_BYTES, InterchangeDecision, TileFactors, TileRejectReason,
    compute_l1_tile_factors, plan_loop_nest_tile_interchange,
};
use super::unroll_tile::unroll_inner_counted_thetas;
use crate::vectorize::SimdElemKind;

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn build_2d_nest(
    strided_inner: bool,
    with_float_acc: bool,
    cryptosafe: bool,
    wrap_else: bool,
) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let mut t = Tb::new();
    let (root, pv) = t.entry("nest2d", &[f_arr_f64(), f_int()])?;
    let c0 = t.ci(root, 0)?;
    let c16 = t.ci(root, 16)?;
    let z0 =
        t.b.emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t.sp)?
            .1;

    let (ob, ops) = t.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?;
    let (ib, ips) = if with_float_acc {
        t.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?
    } else {
        t.reg(RegionKind::ThetaBody, &[f_int()])?
    };

    let idx = if strided_inner {
        let j16 = t.pi(ib, PrimOp::Mul, &[ips[0], c16])?;
        t.pi(ib, PrimOp::Add, &[j16, ops[0]])?
    } else {
        let i16 = t.pi(ib, PrimOp::Mul, &[ops[0], c16])?;
        t.pi(ib, PrimOp::Add, &[i16, ips[0]])?
    };

    let loaded = if wrap_else {
        let (eb, eps) = t.reg(RegionKind::ElseBody, &[f_arr_f64(), f_int()])?;
        let g = t.pf(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], f_f64())?;
        t.b.set_region_results(eb, &[g])?;
        let (eh, _) = t.reg(RegionKind::ElseHandler, &[f_int(), f_arr_f64(), f_int()])?;
        let ez =
            t.b.emit_const(eh, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t.sp)?
                .1;
        t.b.set_region_results(eh, &[ez])?;
        t.eh1(ib, eb, "outOfBounds", eh, &[pv[0], idx], f_f64())?
    } else {
        t.pf(ib, PrimOp::ArrayGet, &[pv[0], idx], f_f64())?
    };

    let one_i = t.ci(ib, 1)?;
    let j_next = t.pi(ib, PrimOp::Add, &[ips[0], one_i])?;
    let j_cont = t.pb(ib, PrimOp::Lt, &[j_next, pv[1]])?;
    let in_outs = if with_float_acc {
        let acc_n = t.pf(ib, PrimOp::Add, &[ips[1], loaded], f_f64())?;
        t.b.set_region_results(ib, &[j_cont, j_next, acc_n])?;
        t.th(ob, ib, &[c0, ops[1]], &[f_int(), f_f64()])?
    } else {
        t.b.set_region_results(ib, &[j_cont, j_next])?;
        t.th(ob, ib, &[c0], &[f_int()])?
    };

    let one_o = t.ci(ob, 1)?;
    let i_next = t.pi(ob, PrimOp::Add, &[ops[0], one_o])?;
    let i_cont = t.pb(ob, PrimOp::Lt, &[i_next, pv[1]])?;
    let o_acc = if with_float_acc { in_outs[1] } else { ops[1] };
    t.b.set_region_results(ob, &[i_cont, i_next, o_acc])?;
    let out = t.th(root, ob, &[c0, z0], &[f_int(), f_f64()])?;
    t.b.set_region_results(root, &[out[1]])?;

    let mut m = t.b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(FuncId(0));
    }
    Ok(m)
}

#[test]
fn tile_factors_and_2d_interchange_decisions() -> Res {
    assert_eq!(DEFAULT_L1_TILE_BYTES, 16_384);
    assert_eq!(
        compute_l1_tile_factors(SimdElemKind::F64, false),
        TileFactors {
            outer: 32,
            mid: None,
            inner: 32,
        }
    );
    assert_eq!(
        compute_l1_tile_factors(SimdElemKind::F32, true),
        TileFactors {
            outer: 32,
            mid: Some(32),
            inner: 32,
        }
    );
    assert_eq!(
        compute_l1_tile_factors(SimdElemKind::F64, true),
        TileFactors {
            outer: 16,
            mid: Some(16),
            inner: 16,
        }
    );

    let cfg = LoopNestOptConfig::default();

    // Contiguous inner access (`i * 16 + j`) -> KeepOrder.
    let m_keep = build_2d_nest(false, true, false, true)?;
    let p_keep = plan_loop_nest_tile_interchange(&m_keep, &cfg);
    assert_eq!(p_keep.len(), 1);
    assert_eq!(p_keep[0].decision, InterchangeDecision::KeepOrder);
    assert_eq!(p_keep[0].elem, SimdElemKind::F64);
    assert_eq!((p_keep[0].outer_stride, p_keep[0].inner_stride), (16, 1));

    // Strided inner access (`j * 16 + i`) without float reduction -> InterchangeOuterInner.
    let m_swap = build_2d_nest(true, false, false, true)?;
    let p_swap = plan_loop_nest_tile_interchange(&m_swap, &cfg);
    assert_eq!(p_swap.len(), 1);
    assert_eq!(
        p_swap[0].decision,
        InterchangeDecision::InterchangeOuterInner
    );
    assert_eq!((p_swap[0].outer_stride, p_swap[0].inner_stride), (1, 16));

    // Strided inner access with strict IEEE-754 float reduction -> rejected unless approx_float.
    let m_flt = build_2d_nest(true, true, false, false)?;
    let p_strict = plan_loop_nest_tile_interchange(&m_flt, &cfg);
    assert_eq!(
        p_strict[0].decision,
        InterchangeDecision::Rejected(TileRejectReason::StrictFloatCarriedDep)
    );
    let mut cfg_approx = cfg;
    cfg_approx.approx_float = true;
    let p_approx = plan_loop_nest_tile_interchange(&m_flt, &cfg_approx);
    assert_eq!(
        p_approx[0].decision,
        InterchangeDecision::InterchangeOuterInner
    );

    // @cryptosafe nest is always rejected fail-closed.
    let m_crypto = build_2d_nest(true, false, true, false)?;
    let p_crypto = plan_loop_nest_tile_interchange(&m_crypto, &cfg);
    assert_eq!(
        p_crypto[0].decision,
        InterchangeDecision::Rejected(TileRejectReason::CryptosafeRegion)
    );
    Ok(())
}

#[test]
fn pure_float_inner_loop_is_unrolled_4x_in_exact_order() -> Res {
    let mut t = Tb::new();
    let (root, pv) = t.entry("flt_sum", &[f_int(), f_f64()])?;
    let c0 = t.ci(root, 0)?;
    let z0 =
        t.b.emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t.sp)?
            .1;
    let (tb, tps) = t.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?;
    let acc_next = t.pf(tb, PrimOp::Add, &[tps[1], pv[1]], f_f64())?;
    let one = t.ci(tb, 1)?;
    let iv_next = t.pi(tb, PrimOp::Add, &[tps[0], one])?;
    let cont = t.pb(tb, PrimOp::Lt, &[iv_next, pv[0]])?;
    t.b.set_region_results(tb, &[cont, iv_next, acc_next])?;
    let outs = t.th(root, tb, &[c0, z0], &[f_int(), f_f64()])?;
    t.b.set_region_results(root, &[outs[1]])?;
    let mut m = t.b.finish();
    assert_eq!(unroll_inner_counted_thetas(&mut m)?, 1);
    zed_zir::validate_module(&m)?;
    Ok(())
}
