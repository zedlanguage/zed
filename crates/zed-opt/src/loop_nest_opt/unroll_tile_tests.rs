//! Focused unit tests for [`super::unroll_tile`] and guarded scalar-load `ElseHandle`
//! acceptance in [`crate::vectorize::loop_plan`].

#![forbid(unsafe_code)]

use zed_num::CanonF64;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
};

use super::tests::{Res, Tb};
use super::unroll_tile::unroll_inner_counted_thetas;
use super::{commit_or_rollback, optimize_loop_nests};
use crate::laws::OptLevel;
use crate::vectorize::{SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization};

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn build_dot_module(
    crypto: bool,
    use_ge: bool,
    passthrough_limit: bool,
) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let mut t = Tb::new();
    let (root, pv) = t.entry("dot", &[f_arr_f64(), f_arr_f64(), f_int()])?;
    let c0 = t.ci(root, 0)?;
    let z0 =
        t.b.emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t.sp)?
            .1;
    let mut tb_facts = vec![f_int(), f_f64()];
    if passthrough_limit {
        tb_facts.push(f_int());
    }
    let (tb, tps) = t.reg(RegionKind::ThetaBody, &tb_facts)?;
    let lim_p = if passthrough_limit { tps[2] } else { pv[2] };
    let ai = t.pf(tb, PrimOp::ArrayGet, &[pv[0], tps[0]], f_f64())?;
    let bi = t.pf(tb, PrimOp::ArrayGet, &[pv[1], tps[0]], f_f64())?;
    let prod = t.pf(tb, PrimOp::Mul, &[ai, bi], f_f64())?;
    let acc_next = t.pf(tb, PrimOp::Add, &[tps[1], prod], f_f64())?;
    let one = t.ci(tb, 1)?;
    let iv_next = t.pi(tb, PrimOp::Add, &[tps[0], one])?;
    let cmp_op = if use_ge { PrimOp::Ge } else { PrimOp::Lt };
    let cont = t.pb(tb, cmp_op, &[iv_next, lim_p])?;
    let mut t_ins = vec![c0, z0];
    let mut t_res = vec![cont, iv_next, acc_next];
    if passthrough_limit {
        t_ins.push(pv[2]);
        t_res.push(lim_p);
    }
    t.b.set_region_results(tb, &t_res)?;
    let t_outs = t.th(root, tb, &t_ins, &tb_facts)?;
    t.b.set_region_results(root, &[t_outs[1]])?;
    let mut m = t.b.finish();
    if crypto {
        m.cryptosafe_funcs.push(FuncId(0));
    }
    Ok(m)
}

#[test]
fn unroll_tile_unrolls_dot_and_respects_cryptosafe_and_guards() -> Res {
    let mut m1 = build_dot_module(false, false, true)?;
    assert_eq!(unroll_inner_counted_thetas(&mut m1)?, 1);
    validate_module(&m1)?;

    let mut m2 = build_dot_module(false, false, false)?;
    let res = optimize_loop_nests(&m2, OptLevel::Release);
    assert_eq!(res.report.inner_loops_unrolled, 1);
    assert!(res.report.changed);
    validate_module(&res.module)?;

    let mut m_crypto = build_dot_module(true, false, true)?;
    assert_eq!(unroll_inner_counted_thetas(&mut m_crypto)?, 0);

    let mut m_ge = build_dot_module(false, true, true)?;
    assert_eq!(unroll_inner_counted_thetas(&mut m_ge)?, 0);
    assert_eq!(unroll_inner_counted_thetas(&mut m2)?, 1);
    Ok(())
}

#[test]
fn vectorize_loop_plan_accepts_guarded_scalar_load_else() -> Res {
    let mut t = Tb::new();
    let (root, pv) = t.entry("get_else", &[f_arr_f64(), f_int()])?;
    let (eb, eps) = t.reg(RegionKind::ElseBody, &[f_arr_f64(), f_int()])?;
    let got = t.pf(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], f_f64())?;
    t.b.set_region_results(eb, &[got])?;
    let (eh, _) = t.reg(RegionKind::ElseHandler, &[f_int(), f_arr_f64(), f_int()])?;
    let z =
        t.b.emit_const(eh, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t.sp)?
            .1;
    t.b.set_region_results(eh, &[z])?;
    let out = t.eh1(root, eb, "outOfBounds", eh, &[pv[0], pv[1]], f_f64())?;
    t.b.set_region_results(root, &[out])?;
    let m = t.b.finish();
    let plan =
        plan_module_loop_vectorization(&m, None, SimdTargetSpec::neon(), SimdElemKind::F64, false)?;
    assert!(plan.rejected_loops.is_empty());
    Ok(())
}

#[test]
fn unroll_tile_and_guarded_else_negative_paths() -> Res {
    // Trivial < 3-node loop is skipped by unroll_tile.
    let mut t = Tb::new();
    let (root, pv) = t.entry("triv", &[f_int()])?;
    let c0 = t.ci(root, 0)?;
    let (tb, tps) = t.reg(RegionKind::ThetaBody, &[f_int()])?;
    let one = t.ci(tb, 1)?;
    let iv_n = t.pi(tb, PrimOp::Add, &[tps[0], one])?;
    let cont = t.pb(tb, PrimOp::Lt, &[iv_n, pv[0]])?;
    t.b.set_region_results(tb, &[cont, iv_n])?;
    let t_outs = t.th(root, tb, &[c0], &[f_int()])?;
    t.b.set_region_results(root, &[t_outs[0]])?;
    let mut m_triv = t.b.finish();
    assert_eq!(unroll_inner_counted_thetas(&mut m_triv)?, 0);

    // Non-numeric 3-node loop (no ArrayGet/Mul) & nested Theta are skipped.
    let mut t_nest = Tb::new();
    let (rn, pvn) = t_nest.entry("nest", &[f_int()])?;
    let c0n = t_nest.ci(rn, 0)?;
    let (ob, ops) = t_nest.reg(RegionKind::ThetaBody, &[f_int()])?;
    let (ib, ips) = t_nest.reg(RegionKind::ThetaBody, &[f_int()])?;
    let i1 = t_nest.ci(ib, 1)?;
    let inx = t_nest.pi(ib, PrimOp::Add, &[ips[0], i1])?;
    let ic = t_nest.pb(ib, PrimOp::Lt, &[inx, pvn[0]])?;
    t_nest.b.set_region_results(ib, &[ic, inx])?;
    let _ = t_nest.th(ob, ib, &[ops[0]], &[f_int()])?;
    let o1 = t_nest.ci(ob, 1)?;
    let onx = t_nest.pi(ob, PrimOp::Add, &[ops[0], o1])?;
    let oc = t_nest.pb(ob, PrimOp::Lt, &[onx, pvn[0]])?;
    t_nest.b.set_region_results(ob, &[oc, onx])?;
    let o_out = t_nest.th(rn, ob, &[c0n], &[f_int()])?;
    t_nest.b.set_region_results(rn, &[o_out[0]])?;
    let mut m_nest = t_nest.b.finish();
    assert_eq!(unroll_inner_counted_thetas(&mut m_nest)?, 0);

    // ElseHandle with arithmetic + ArrayGet is accepted; ElseHandle with Div is rejected.
    let mut t2 = Tb::new();
    let (r2, pv2) = t2.entry("eh_div", &[f_int(), f_int()])?;
    let (eb2, eps2) = t2.reg(RegionKind::ElseBody, &[f_int(), f_int()])?;
    let sum2 = t2.pi(eb2, PrimOp::Add, &[eps2[0], eps2[1]])?;
    let div2 = t2.pi(eb2, PrimOp::Div, &[sum2, eps2[1]])?;
    t2.b.set_region_results(eb2, &[div2])?;
    let (eh2, _) = t2.reg(RegionKind::ElseHandler, &[f_int(), f_int(), f_int()])?;
    let z2 = t2.ci(eh2, 0)?;
    t2.b.set_region_results(eh2, &[z2])?;
    let out2 = t2.eh1(r2, eb2, "divByZero", eh2, &[pv2[0], pv2[1]], f_int())?;
    t2.b.set_region_results(r2, &[out2])?;
    let m2 = t2.b.finish();
    let plan2 = plan_module_loop_vectorization(
        &m2,
        None,
        SimdTargetSpec::avx2(),
        SimdElemKind::I64,
        false,
    )?;
    assert!(plan2.vectorized_loops.is_empty());

    // Cover fail-closed rollback path on invalid ZIR.
    // < 3-node Theta body hits n_nodes < 3 guard.
    let mut t_tiny = Tb::new();
    let (rt, _) = t_tiny.entry("tiny", &[f_int()])?;
    let c0t = t_tiny.ci(rt, 0)?;
    let (tbt, tpt) = t_tiny.reg(RegionKind::ThetaBody, &[f_int()])?;
    let fls = t_tiny
        .b
        .emit_const(
            tbt,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            t_tiny.sp,
        )?
        .1;
    t_tiny.b.set_region_results(tbt, &[fls, tpt[0]])?;
    let ot = t_tiny.th(rt, tbt, &[c0t], &[f_int()])?;
    t_tiny.b.set_region_results(rt, &[ot[0]])?;
    assert_eq!(unroll_inner_counted_thetas(&mut t_tiny.b.finish())?, 0);

    // RegionParam continue predicate (not NodeOutput) hits line 143 guard.
    let mut t_rp = Tb::new();
    let (rr, pvr) = t_rp.entry(
        "rp",
        &[f_arr_f64(), f_int(), EdgeFact::typed(ZirType::Bool)],
    )?;
    let c0r = t_rp.ci(rr, 0)?;
    let (tbr, tpr) = t_rp.reg(
        RegionKind::ThetaBody,
        &[f_int(), EdgeFact::typed(ZirType::Bool)],
    )?;
    let _g = t_rp.pf(tbr, PrimOp::ArrayGet, &[pvr[0], tpr[0]], f_f64())?;
    let o1r = t_rp.ci(tbr, 1)?;
    let iv_r = t_rp.pi(tbr, PrimOp::Add, &[tpr[0], o1r])?;
    t_rp.b.set_region_results(tbr, &[tpr[1], iv_r, tpr[1]])?;
    let or = t_rp.th(
        rr,
        tbr,
        &[c0r, pvr[2]],
        &[f_int(), EdgeFact::typed(ZirType::Bool)],
    )?;
    t_rp.b.set_region_results(rr, &[or[0]])?;
    assert_eq!(unroll_inner_counted_thetas(&mut t_rp.b.finish())?, 0);

    let mut bad = m2.clone();
    bad.entry = Some(FuncId(999));
    assert!(!commit_or_rollback(&mut bad, m2, true));
    Ok(())
}

#[test]
fn unroll_tile_enforces_subtree_node_subregion_and_module_budgets() -> Res {
    // 1. Body exceeding MAX_UNROLL_BODY_NODES (36) is skipped.
    let mut t_big = Tb::new();
    let (rb, pvb) = t_big.entry("big_body", &[f_arr_f64(), f_int()])?;
    let c0b = t_big.ci(rb, 0)?;
    let z0b = t_big
        .b
        .emit_const(rb, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t_big.sp)?
        .1;
    let (tbb, tpb) = t_big.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?;
    let mut acc = tpb[1];
    let elem = t_big.pf(tbb, PrimOp::ArrayGet, &[pvb[0], tpb[0]], f_f64())?;
    for _ in 0..38 {
        acc = t_big.pf(tbb, PrimOp::Add, &[acc, elem], f_f64())?;
    }
    let oneb = t_big.ci(tbb, 1)?;
    let ivb = t_big.pi(tbb, PrimOp::Add, &[tpb[0], oneb])?;
    let contb = t_big.pb(tbb, PrimOp::Lt, &[ivb, pvb[1]])?;
    t_big.b.set_region_results(tbb, &[contb, ivb, acc])?;
    let ob = t_big.th(rb, tbb, &[c0b, z0b], &[f_int(), f_f64()])?;
    t_big.b.set_region_results(rb, &[ob[1]])?;
    let mut m_big = t_big.b.finish();
    assert_eq!(unroll_inner_counted_thetas(&mut m_big)?, 0);

    // 2. Body exceeding MAX_UNROLL_SUBREGIONS (4) via 2 ElseHandle pairs (5 subregions) is skipped.
    let mut t_sub = Tb::new();
    let (rs, pvs) = t_sub.entry("sub_cap", &[f_arr_f64(), f_int()])?;
    let c0s = t_sub.ci(rs, 0)?;
    let z0s = t_sub
        .b
        .emit_const(rs, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t_sub.sp)?
        .1;
    let (tbs, tps) = t_sub.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?;
    let mut acc_s = tps[1];
    for _ in 0..2 {
        let (eb, eps) = t_sub.reg(RegionKind::ElseBody, &[f_arr_f64(), f_int()])?;
        let got = t_sub.pf(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], f_f64())?;
        t_sub.b.set_region_results(eb, &[got])?;
        let (eh, _) = t_sub.reg(RegionKind::ElseHandler, &[f_int(), f_arr_f64(), f_int()])?;
        let z = t_sub
            .b
            .emit_const(eh, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t_sub.sp)?
            .1;
        t_sub.b.set_region_results(eh, &[z])?;
        let g = t_sub.eh1(tbs, eb, "outOfBounds", eh, &[pvs[0], tps[0]], f_f64())?;
        acc_s = t_sub.pf(tbs, PrimOp::Add, &[acc_s, g], f_f64())?;
    }
    let ones = t_sub.ci(tbs, 1)?;
    let ivs = t_sub.pi(tbs, PrimOp::Add, &[tps[0], ones])?;
    let conts = t_sub.pb(tbs, PrimOp::Lt, &[ivs, pvs[1]])?;
    t_sub.b.set_region_results(tbs, &[conts, ivs, acc_s])?;
    let os = t_sub.th(rs, tbs, &[c0s, z0s], &[f_int(), f_f64()])?;
    t_sub.b.set_region_results(rs, &[os[1]])?;
    let mut m_sub = t_sub.b.finish();
    assert_eq!(unroll_inner_counted_thetas(&mut m_sub)?, 0);

    // 3. Large module (> 2048 nodes) activates LARGE_MODULE_UNROLL_EXPANDED_NODES (96):
    //    only a bounded subset of 6 identical dot loops is unrolled, and the result stays valid.
    let mut t_lm = Tb::new();
    let (rl, pvl) = t_lm.entry("large_mod", &[f_arr_f64(), f_arr_f64(), f_int()])?;
    let c0l = t_lm.ci(rl, 0)?;
    let mut acc_l = t_lm
        .b
        .emit_const(rl, ConstVal::F64(CanonF64::new(0.0)), f_f64(), t_lm.sp)?
        .1;
    // Pad module past LARGE_MODULE_NODE_CAP (2048).
    let mut pad = pvl[2];
    let one_pad = t_lm.ci(rl, 1)?;
    for _ in 0..2060 {
        pad = t_lm.pi(rl, PrimOp::Add, &[pad, one_pad])?;
    }
    let _ = pad;
    for _ in 0..6 {
        let (tbl, tpl) = t_lm.reg(RegionKind::ThetaBody, &[f_int(), f_f64()])?;
        let ai = t_lm.pf(tbl, PrimOp::ArrayGet, &[pvl[0], tpl[0]], f_f64())?;
        let bi = t_lm.pf(tbl, PrimOp::ArrayGet, &[pvl[1], tpl[0]], f_f64())?;
        let prod = t_lm.pf(tbl, PrimOp::Mul, &[ai, bi], f_f64())?;
        let an = t_lm.pf(tbl, PrimOp::Add, &[tpl[1], prod], f_f64())?;
        let onel = t_lm.ci(tbl, 1)?;
        let ivl = t_lm.pi(tbl, PrimOp::Add, &[tpl[0], onel])?;
        let contl = t_lm.pb(tbl, PrimOp::Lt, &[ivl, pvl[2]])?;
        t_lm.b.set_region_results(tbl, &[contl, ivl, an])?;
        let ol = t_lm.th(rl, tbl, &[c0l, acc_l], &[f_int(), f_f64()])?;
        acc_l = ol[1];
    }
    t_lm.b.set_region_results(rl, &[acc_l])?;
    let mut m_lm = t_lm.b.finish();
    let unrolled = unroll_inner_counted_thetas(&mut m_lm)?;
    assert!(
        (1..6).contains(&unrolled),
        "expected large-module budget to cap unrolling between 1 and 5 of 6 loops, got {unrolled}"
    );
    validate_module(&m_lm)?;
    Ok(())
}
