//! Final branch/region coverage closure for `slp_plan/{mod,mem}`, `iv_mod_sr/affine`,
//! `nested_licm/inner`, and `par_vec_plan/affine`.

#![forbid(unsafe_code)]

use zed_num::{CanonF64, Int};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, PrimOp, RegionKind, ZirType, validate_module,
};

use crate::vectorize::{SimdTargetSpec, plan_module_slp_packs};

use super::tests::{EF, Res, Tb, dom_iv, f_arr_i, f_int};
use super::{
    LoopNestOptConfig, hoist_inner_loop_invariants, plan_loop_nest_par_vec,
    strength_reduce_affine_ivs,
};

fn f_f64() -> EF {
    EdgeFact::typed(ZirType::F64)
}

fn f_f32() -> EF {
    EdgeFact::typed(ZirType::F32)
}

#[test]
fn slp_mod_and_mem_full_op_and_bounds_closure() -> Res {
    let mut t = Tb::new();
    let d_ok = dom_iv(0, 100);
    let mut d_bot = f_int();
    d_bot.domain = Some(DomainSummary::bottom());
    let mut d_big = f_int();
    d_big.domain = Some(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(0)),
        hi: Some(Int::from(i64::MAX)),
    }));
    let (fr, fp) = t.entry(
        "slp_all",
        &[f_f64(), f_f32(), d_ok.clone(), d_bot, d_big, f_int()],
    )?;
    let (xf, x32, xi, xbot, xbig, xunb) = (fp[0], fp[1], fp[2], fp[3], fp[4], fp[5]);
    // 2 lanes of every float & bitwise SLP op so zed_opt unit binary covers classify_slp_op
    let mut last = xf;
    for op in [PrimOp::Add, PrimOp::Sub, PrimOp::Mul] {
        let a = t.pf(fr, op, &[xf, xf], f_f64())?;
        let b = t.pf(fr, op, &[xf, xf], f_f64())?;
        last = t.pf(fr, PrimOp::Add, &[a, b], f_f64())?;
        let _ = t.pf(fr, op, &[x32, x32], f_f32())?;
        let _ = t.pf(fr, op, &[x32, x32], f_f32())?;
    }
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
    ] {
        let _ = t.pf(fr, op, &[xi, xi], d_ok.clone())?;
        let _ = t.pf(fr, op, &[xi, xi], d_ok.clone())?;
    }
    // Negative bounds paths for exact_i64_bounds / int_op_proved_no_i64_overflow
    let _ = t.pf(fr, PrimOp::Add, &[xbot, xi], d_ok.clone())?;
    let _ = t.pf(fr, PrimOp::Add, &[xi, xunb], d_ok.clone())?;
    let _ = t.pf(fr, PrimOp::Add, &[xbig, xbig], d_ok.clone())?;
    let _ = t.pf(fr, PrimOp::Sub, &[xbig, xbig], d_ok.clone())?;
    let _ = t.pf(fr, PrimOp::Mul, &[xbig, xbig], d_ok.clone())?;
    let _ = t.pf(fr, PrimOp::Add, &[xi, xi], f_int())?;
    let mut d_top = f_int();
    d_top.domain = Some(DomainSummary::default());
    let _ = t.pf(fr, PrimOp::Add, &[xi, xi], d_top)?;
    let add_nc = t.pi(fr, PrimOp::Add, &[xunb, xunb])?;
    let sub_nc = t.pi(fr, PrimOp::Sub, &[xunb, xunb])?;
    let a_emp =
        t.b.emit_const(fr, ConstVal::Int(Int::from(0)), f_int(), t.sp)?
            .1;
    let _ = (add_nc, sub_nc, a_emp);
    t.b.set_region_results(fr, &[last])?;
    let m = t.b.finish();
    let plan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), false)?;
    assert!(plan.packs.len() >= 10);
    let _ = plan_module_slp_packs(&m, SimdTargetSpec::avx512_evl(), false)?;
    let _ = plan_module_slp_packs(&m, SimdTargetSpec::scalar_only(), false)?;
    Ok(())
}

#[test]
fn affine_sr_inner_licm_and_par_vec_negative_edge_closure() -> Res {
    // 1. affine_sr: F64 mul (non-Int), Mul of non-IVs, and non-affine inner ops
    let mut t = Tb::new();
    let (fr, fp) = t.entry("aff_neg", &[f_int(), f_int(), f_f64()])?;
    let (n, s, fv) = (fp[0], fp[1], fp[2]);
    let z0 = t.ci(fr, 0)?;
    let out = t.loop1(fr, 0, n, z0, f_int(), |t, b, k, acc| {
        let _fm = t.pf(b, PrimOp::Mul, &[fv, fv], f_f64())?;
        let ss = t.pi(b, PrimOp::Mul, &[s, s])?;
        let ks = t.pi(b, PrimOp::Mul, &[k, s])?;
        let c1_out = z0;
        let _k0 = t.pi(b, PrimOp::Mul, &[k, c1_out])?;
        let s1 = t.pi(b, PrimOp::Add, &[acc, ss])?;
        t.pi(b, PrimOp::Add, &[s1, ks])
    })?;
    t.b.set_region_results(fr, &[out])?;
    let mut m = t.b.finish();
    assert!(strength_reduce_affine_ivs(&mut m)? >= 1);
    validate_module(&m)?;

    // 2. par_vec_plan/affine: ArraySet with invariant-only idx + param-passthrough array
    let mut t2 = Tb::new();
    let (fr2, fp2) = t2.entry("pv_neg", &[f_arr_i(), f_int(), f_int()])?;
    let z2 = t2.ci(fr2, 0)?;
    let tf2 = [f_int(), f_arr_i(), f_int(), f_int()];
    let (jb2, jp2) = t2.reg(RegionKind::ThetaBody, &tf2)?;
    let (j2, a2, rb2, passthru) = (jp2[0], jp2[1], jp2[2], jp2[3]);
    let rb_add = t2.pi(jb2, PrimOp::Add, &[rb2, rb2])?;
    let c1 = t2.ci(jb2, 1)?;
    let a2_next = t2.pf(jb2, PrimOp::ArraySet, &[a2, rb_add, c1], f_arr_i())?;
    t2.close_iv(jb2, j2, 1, fp2[1], &[a2_next, rb2, rb2])?;
    let _ = passthru;
    let o2 = t2.th(fr2, jb2, &[z2, fp2[0], fp2[2], z2], &tf2)?;
    t2.b.set_region_results(fr2, &[o2[1]])?;
    let m2 = t2.b.finish();
    let p2 = plan_loop_nest_par_vec(&m2, &LoopNestOptConfig::default());
    assert!(!p2.is_empty());

    // 3. nested_licm/inner: ElseHandle with HeapRc output (ArraySet) + non-hoistable body
    let mut t3 = Tb::new();
    let (fr3, fp3) = t3.entry("licm_neg", &[f_arr_i(), f_int(), f_int()])?;
    let z3 = t3.ci(fr3, 0)?;
    let tf3 = [f_int(), f_arr_i(), f_int()];
    let (jb3, jp3) = t3.reg(RegionKind::ThetaBody, &tf3)?;
    let (j3, a3, rb3) = (jp3[0], jp3[1], jp3[2]);
    let (eb3, ep3) = t3.reg(RegionKind::ElseBody, &[f_arr_i(), f_int(), f_int()])?;
    let v3 = t3.pi(eb3, PrimOp::Add, &[ep3[1], ep3[2]])?;
    let as3 = t3.pf(eb3, PrimOp::ArraySet, &[ep3[0], ep3[1], v3], f_arr_i())?;
    t3.b.set_region_results(eb3, &[as3])?;
    let oob_f = EF::typed(ZirType::Atom(Some(t3.i.intern("outOfBounds"))));
    let (eh3, ehp3) = t3.reg(
        RegionKind::ElseHandler,
        &[oob_f, f_arr_i(), f_int(), f_int()],
    )?;
    t3.b.set_region_results(eh3, &[ehp3[1]])?;
    let a3_next = t3.eh1(jb3, eb3, "outOfBounds", eh3, &[a3, j3, rb3], f_arr_i())?;
    let c0f =
        t3.b.emit_const(jb3, ConstVal::F64(CanonF64::new(1.0)), f_f64(), t3.sp)?
            .1;
    let _ = t3.pf(jb3, PrimOp::Add, &[c0f, c0f], f_f64())?;
    t3.close_iv(jb3, j3, 1, fp3[1], &[a3_next, rb3])?;
    let o3 = t3.th(fr3, jb3, &[z3, fp3[0], fp3[2]], &tf3)?;
    t3.b.set_region_results(fr3, &[o3[1]])?;
    let mut m3 = t3.b.finish();
    let _ = hoist_inner_loop_invariants(&mut m3)?;
    validate_module(&m3)?;
    Ok(())
}

#[test]
fn cov_d_invalid_module_guarded_par_vec_and_unrefined_iv_init() -> Res {
    // 1. Invalid module error paths for hoist_inner_loop_invariants & strength_reduce_affine_ivs
    let mut bad = Tb::new().b.finish();
    bad.entry = Some(zed_zir::FuncId(99));
    assert!(hoist_inner_loop_invariants(&mut bad).is_err());
    assert!(strength_reduce_affine_ivs(&mut bad).is_err());

    // 2. affine_sr: unrefined iv_init + non-neg iv_p (hits RHS of || on line 318)
    let mut t = Tb::new();
    let (fr, fp) = t.entry("unref_init", &[f_int(), f_int(), f_int()])?;
    let (n, stride, init_u) = (fp[0], fp[1], fp[2]);
    let z0 = t.ci(fr, 0)?;
    let tf = [dom_iv(0, 1000), f_int(), dom_iv(0, 1000)];
    let (kb, kp) = t.reg(RegionKind::ThetaBody, &tf)?;
    let (k, acc, sp) = (kp[0], kp[1], kp[2]);
    let mk = t.pi(kb, PrimOp::Mul, &[k, sp])?;
    let an = t.pi(kb, PrimOp::Add, &[acc, mk])?;
    t.close_iv(kb, k, 1, n, &[an, sp])?;
    let o = t.th(fr, kb, &[init_u, z0, stride], &tf)?;
    t.b.set_region_results(fr, &[o[1]])?;
    let mut m = t.b.finish();
    assert!(strength_reduce_affine_ivs(&mut m)? >= 1);
    validate_module(&m)?;

    // 3. par_vec_plan/affine: guarded ElseHandle ArraySet with row_base + j
    let mut t2 = Tb::new();
    let (fr2, fp2) = t2.entry("pv_eh", &[f_arr_i(), f_int(), f_int()])?;
    let z2 = t2.ci(fr2, 0)?;
    let tf2 = [f_int(), f_arr_i(), f_int()];
    let (jb2, jp2) = t2.reg(RegionKind::ThetaBody, &tf2)?;
    let (j2, a2, rb2) = (jp2[0], jp2[1], jp2[2]);
    let (eb2, ep2) = t2.reg(RegionKind::ElseBody, &[f_arr_i(), f_int(), f_int()])?;
    let idx2 = t2.pi(eb2, PrimOp::Add, &[ep2[2], ep2[1]])?;
    let c9 = t2.ci(eb2, 9)?;
    let as2 = t2.pf(eb2, PrimOp::ArraySet, &[ep2[0], idx2, c9], f_arr_i())?;
    t2.b.set_region_results(eb2, &[as2])?;
    let oob_f = EF::typed(ZirType::Atom(Some(t2.i.intern("outOfBounds"))));
    let (eh2, ehp2) = t2.reg(
        RegionKind::ElseHandler,
        &[oob_f, f_arr_i(), f_int(), f_int()],
    )?;
    t2.b.set_region_results(eh2, &[ehp2[1]])?;
    let a2_next = t2.eh1(jb2, eb2, "outOfBounds", eh2, &[a2, j2, rb2], f_arr_i())?;
    t2.close_iv(jb2, j2, 1, fp2[1], &[a2_next, rb2])?;
    let o2 = t2.th(fr2, jb2, &[z2, fp2[0], fp2[2]], &tf2)?;
    t2.b.set_region_results(fr2, &[o2[1]])?;
    let m2 = t2.b.finish();
    let p2 = plan_loop_nest_par_vec(&m2, &LoopNestOptConfig::default());
    assert!(!p2.is_empty());
    Ok(())
}
