//! Exhaustive unit coverage for inner-`Theta`/`ElseHandle` LICM (`nested_licm/inner`),
//! affine IV strength reduction (`iv_mod_sr/affine`), 2D row-major `par_vec_plan`,
//! and contiguous memory SLP / guarded `ArraySet` vectorization.

#![forbid(unsafe_code)]

use crate::OptLevel;
use zed_num::CanonF64;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, PrimOp, Purity, RegionKind, ValueId, ZirType,
    validate_module,
};

use crate::vectorize::{
    LoopVecPlan, LoopVecRejectReason, SimdElemKind, SimdTargetSpec, SlpPackOp,
    plan_module_loop_vectorization, plan_module_slp_packs,
};

use super::tests::{EF, R, Res, Tb, V, ZRes, dom_iv, f_arr_i, f_int, has_rej};
use super::{
    LoopNestOptConfig, LoopParVecPlan, ParVecRejectReason, hoist_inner_loop_invariants,
    optimize_loop_nests_with_config, plan_loop_nest_par_vec, strength_reduce_affine_ivs,
};

fn f_f64() -> EF {
    EdgeFact::typed(ZirType::F64)
}

fn f_arr_f() -> EF {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn cf64(t: &mut Tb, r: R, v: f64) -> ZRes<V> {
    let cv = ConstVal::F64(CanonF64::new(v));
    Ok(t.b.emit_const(r, cv, f_f64(), t.sp)?.1)
}

fn mk_eh_load(
    t: &mut Tb,
    parent: R,
    ins: &[V],
    pfacts: &[EF],
    out_f: EF,
    with_default: bool,
    idx_fn: impl FnOnce(&mut Tb, R, &[V]) -> ZRes<V>,
) -> ZRes<V> {
    let (eb, ep) = t.reg(RegionKind::ElseBody, pfacts)?;
    let idx = idx_fn(t, eb, &ep)?;
    let v = t.pf(eb, PrimOp::ArrayGet, &[ep[0], idx], out_f.clone())?;
    t.b.set_region_results(eb, &[v])?;
    let oob_f = EF::typed(ZirType::Atom(Some(t.i.intern("outOfBounds"))));
    let mut h_facts = vec![oob_f];
    h_facts.extend_from_slice(pfacts);
    let (eh, _) = t.reg(RegionKind::ElseHandler, &h_facts)?;
    let fb = match out_f.ty {
        ZirType::F64 => cf64(t, eh, 0.0)?,
        _ => t.ci(eh, 0)?,
    };
    t.b.set_region_results(eh, &[fb])?;
    let def_arm = if with_default {
        let (dh, _) = t.reg(RegionKind::ElseHandler, &h_facts)?;
        let dfb = match out_f.ty {
            ZirType::F64 => cf64(t, dh, 0.0)?,
            _ => t.ci(dh, 0)?,
        };
        t.b.set_region_results(dh, &[dfb])?;
        Some(dh)
    } else {
        None
    };
    let arm = ElseArm {
        atom: t.i.intern("outOfBounds"),
        handler: eh,
    };
    let outs =
        t.b.emit_else_handle(parent, eb, &[arm], def_arm, ins, &[out_f], t.sp)?
            .1;
    Ok(outs[0])
}

#[test]
fn inner_licm_hoists_nested_prims_else_body_cse_and_guarded_loads() -> Res {
    let fi = dom_iv(0, 1000);
    let mut t = Tb::new();
    let (fr, fp) = t.entry("f", &[f_arr_f(), fi.clone(), fi.clone()])?;
    let (arr, n, i_val) = (fp[0], fp[1], fp[2]);
    let zero_f = cf64(&mut t, fr, 0.0)?;
    let z0 = t.ci(fr, 0)?;
    let tfacts = [fi.clone(), f_f64(), f_arr_f(), fi.clone(), fi.clone()];
    let (jb, jp) = t.reg(RegionKind::ThetaBody, &tfacts)?;
    let (j, acc, a_p, n_p, i_p) = (jp[0], jp[1], jp[2], jp[3], jp[4]);
    let row1 = t.pf(jb, PrimOp::Mul, &[i_p, n_p], fi.clone())?;
    let row2 = t.pf(jb, PrimOp::Mul, &[i_p, n_p], fi.clone())?;
    let c3 = t.ci(jb, 3)?;
    let row_c = t.pf(jb, PrimOp::Add, &[row1, c3], fi.clone())?;
    let _alen = t.pf(jb, PrimOp::ArrayLen, &[a_p], fi.clone())?;
    let _rc_int = t.pi(jb, PrimOp::Mul, &[i_p, n_p])?;
    let inv_load = mk_eh_load(
        &mut t,
        jb,
        &[a_p, row_c],
        &[f_arr_f(), fi.clone()],
        f_f64(),
        true,
        |_t, _eb, ep| Ok(ep[1]),
    )?;
    let var_load = mk_eh_load(
        &mut t,
        jb,
        &[a_p, i_p, n_p, j],
        &[f_arr_f(), fi.clone(), fi.clone(), fi.clone()],
        f_f64(),
        false,
        |t, eb, ep| {
            let rn = t.pf(eb, PrimOp::Mul, &[ep[1], ep[2]], dom_iv(0, 1000))?;
            t.pf(eb, PrimOp::Add, &[rn, ep[3]], dom_iv(0, 1000))
        },
    )?;
    let _div = t.pf(jb, PrimOp::Div, &[row2, n_p], fi.clone())?;
    let mut imp_f = fi.clone();
    imp_f.purity = Purity::Impure;
    let _imp = t.pf(jb, PrimOp::Add, &[i_p, n_p], imp_f)?;
    let sum1 = t.pf(jb, PrimOp::Add, &[acc, inv_load], f_f64())?;
    let acc_next = t.pf(jb, PrimOp::Add, &[sum1, var_load], f_f64())?;
    t.close_iv(jb, j, 1, n_p, &[acc_next, a_p, n_p, i_p])?;
    let outs = t.th(fr, jb, &[z0, zero_f, arr, n, i_val], &tfacts)?;
    t.b.set_region_results(fr, &[outs[1]])?;

    let mut m = t.b.finish();
    let hoisted = hoist_inner_loop_invariants(&mut m)?;
    assert!(
        hoisted >= 5,
        "expected >=5 hoisted invariants, got {hoisted}"
    );
    validate_module(&m)?;

    // @cryptosafe negative control: zero hoisted
    let mut t2 = Tb::new();
    let (fr2, fp2) = t2.entry("crypto", &[f_int(), f_int()])?;
    let out2 = t2.loop1(fr2, 0, fp2[0], fp2[1], f_int(), |t, b, _, a| {
        let p = t.pi(b, PrimOp::Mul, &[fp2[0], fp2[1]])?;
        t.pi(b, PrimOp::Add, &[a, p])
    })?;
    t2.b.set_region_results(fr2, &[out2])?;
    let mut m2 = t2.b.finish();
    m2.cryptosafe_funcs.push(FuncId(0));
    assert_eq!(hoist_inner_loop_invariants(&mut m2)?, 0);
    Ok(())
}

#[test]
fn affine_iv_sr_fuses_dedups_handles_nonzero_init_and_respects_guards() -> Res {
    let mut t = Tb::new();
    let (fr, fp) = t.entry("aff", &[f_int(), f_int(), f_int(), f_arr_i()])?;
    let (n, stride, base, arr) = (fp[0], fp[1], fp[2], fp[3]);
    let init_k = t.ci(fr, 2)?;
    let init_acc = t.ci(fr, 0)?;
    let tfacts = [
        dom_iv(0, 1000),
        f_int(),
        dom_iv(0, 1000),
        dom_iv(0, 1000),
        f_arr_i(),
    ];
    let (kb, kp) = t.reg(RegionKind::ThetaBody, &tfacts)?;
    let (k, acc, s_p, b_p, a_p) = (kp[0], kp[1], kp[2], kp[3], kp[4]);
    let m1 = t.pi(kb, PrimOp::Mul, &[k, s_p])?;
    let a1 = t.pi(kb, PrimOp::Add, &[m1, b_p])?;
    let eh_v = mk_eh_load(
        &mut t,
        kb,
        &[a_p, k, s_p, b_p],
        &[f_arr_i(), dom_iv(0, 1000), dom_iv(0, 1000), dom_iv(0, 1000)],
        f_int(),
        false,
        |t, eb, ep| {
            let em = t.pi(eb, PrimOp::Mul, &[ep[2], ep[1]])?;
            t.pi(eb, PrimOp::Add, &[ep[3], em])
        },
    )?;
    let c5 = t.ci(kb, 5)?;
    let m5 = t.pi(kb, PrimOp::Mul, &[k, c5])?;
    let m5_dup = t.pi(kb, PrimOp::Add, &[m5, m5])?;
    let c1 = t.ci(kb, 1)?;
    let m_triv = t.pi(kb, PrimOp::Mul, &[k, c1])?;
    let mut imp_f = f_int();
    imp_f.purity = Purity::Impure;
    let m_imp = t.pf(kb, PrimOp::Mul, &[k, s_p], imp_f)?;
    let s1 = t.pi(kb, PrimOp::Add, &[acc, a1])?;
    let s2 = t.pi(kb, PrimOp::Add, &[s1, eh_v])?;
    let s3 = t.pi(kb, PrimOp::Add, &[s2, m5_dup])?;
    let s4 = t.pi(kb, PrimOp::Add, &[s3, m_triv])?;
    let acc_next = t.pi(kb, PrimOp::Add, &[s4, m_imp])?;
    t.close_iv(kb, k, 1, n, &[acc_next, s_p, b_p, a_p])?;
    let outs = t.th(fr, kb, &[init_k, init_acc, stride, base, arr], &tfacts)?;
    t.b.set_region_results(fr, &[outs[1]])?;

    let mut m = t.b.finish();
    let n_sr = strength_reduce_affine_ivs(&mut m)?;
    assert!(n_sr >= 3, "expected >=3 affine SR sites, got {n_sr}");
    validate_module(&m)?;

    // Zero-init path (iv_init == 0, both standalone and with base)
    let mut tz = Tb::new();
    let (frz, fpz) = tz.entry("aff0", &[f_int(), f_int()])?;
    let outz = tz.loop1(frz, 0, fpz[0], fpz[1], f_int(), |t, b, k, a| {
        let c7 = t.ci(b, 7)?;
        let mk = t.pi(b, PrimOp::Mul, &[k, c7])?;
        let mk_b = t.pi(b, PrimOp::Add, &[mk, fpz[1]])?;
        t.pi(b, PrimOp::Add, &[a, mk_b])
    })?;
    tz.b.set_region_results(frz, &[outz])?;
    let mut mz = tz.b.finish();
    assert!(strength_reduce_affine_ivs(&mut mz)? >= 1);
    validate_module(&mz)?;
    Ok(())
}

#[test]
fn par_vec_plan_2d_row_major_and_carried_affine_iv() -> Res {
    let mut t = Tb::new();
    let (fr, fp) = t.entry("row2d", &[f_arr_i(), f_int(), f_int(), f_int()])?;
    let (arr, n, row_base, stride) = (fp[0], fp[1], fp[2], fp[3]);
    let z0 = t.ci(fr, 0)?;
    let tfacts = [f_int(), f_arr_i(), f_int(), f_int(), f_int()];
    let (jb, jp) = t.reg(RegionKind::ThetaBody, &tfacts)?;
    let (j, a_p, rb_p, aff_p, s_p) = (jp[0], jp[1], jp[2], jp[3], jp[4]);
    let idx = t.pi(jb, PrimOp::Add, &[rb_p, j])?;
    let cur = t.pf(jb, PrimOp::ArrayGet, &[a_p, idx], f_int())?;
    let nv = t.pi(jb, PrimOp::Add, &[cur, aff_p])?;
    let a_next = t.pf(jb, PrimOp::ArraySet, &[a_p, idx, nv], f_arr_i())?;
    let aff_next = t.pi(jb, PrimOp::Add, &[aff_p, s_p])?;
    t.close_iv(jb, j, 1, n, &[a_next, rb_p, aff_next, s_p])?;
    let outs = t.th(fr, jb, &[z0, arr, row_base, z0, stride], &tfacts)?;
    t.b.set_region_results(fr, &[outs[1]])?;
    let m = t.b.finish();
    let cfg = LoopNestOptConfig::default();
    let plans = plan_loop_nest_par_vec(&m, &cfg);
    assert!(
        plans
            .iter()
            .any(|e| matches!(e.plan, LoopParVecPlan::DataParallel { .. }))
    );

    // Cross-iteration read c[row_base + j - 1] must be rejected
    let mut tb = Tb::new();
    let (fb, fpb) = tb.entry("bad2d", &[f_arr_i(), f_int(), f_int()])?;
    let z = tb.ci(fb, 0)?;
    let bfacts = [f_int(), f_arr_i(), f_int()];
    let (bb, bp) = tb.reg(RegionKind::ThetaBody, &bfacts)?;
    let (bj, ba, brb) = (bp[0], bp[1], bp[2]);
    let one_b = tb.ci(bb, 1)?;
    let jm1 = tb.pi(bb, PrimOp::Sub, &[bj, one_b])?;
    let r_idx = tb.pi(bb, PrimOp::Add, &[brb, jm1])?;
    let w_idx = tb.pi(bb, PrimOp::Add, &[bj, brb])?;
    let prev = tb.pf(bb, PrimOp::ArrayGet, &[ba, r_idx], f_int())?;
    let ba_next = tb.pf(bb, PrimOp::ArraySet, &[ba, w_idx, prev], f_arr_i())?;
    tb.close_iv(bb, bj, 1, fpb[1], &[ba_next, brb])?;
    let bouts = tb.th(fb, bb, &[z, fpb[0], fpb[2]], &bfacts)?;
    tb.b.set_region_results(fb, &[bouts[1]])?;
    let mb = tb.b.finish();
    let bad_plans = plan_loop_nest_par_vec(&mb, &cfg);
    assert!(has_rej(
        &bad_plans,
        ParVecRejectReason::CrossIterationDependence
    ));
    Ok(())
}

#[test]
fn slp_contiguous_loads_stores_and_guarded_array_set_loop_plan() -> Res {
    let all_ops = [
        SlpPackOp::AddF64,
        SlpPackOp::SubF64,
        SlpPackOp::MulF64,
        SlpPackOp::AddF32,
        SlpPackOp::SubF32,
        SlpPackOp::MulF32,
        SlpPackOp::AddI64,
        SlpPackOp::SubI64,
        SlpPackOp::MulI64,
        SlpPackOp::BitAndI64,
        SlpPackOp::BitOrI64,
        SlpPackOp::BitXorI64,
        SlpPackOp::LoadF64,
        SlpPackOp::LoadI64,
        SlpPackOp::StoreF64,
        SlpPackOp::StoreI64,
    ];
    for (i, op) in all_ops.iter().enumerate() {
        assert_eq!(op.tag(), (i + 1) as u8);
        let _ = op.elem();
    }

    let mut t = Tb::new();
    let (fr, fp) = t.entry("slp_mem", &[f_arr_f(), f_arr_i(), f_int()])?;
    let (af, ai, base) = (fp[0], fp[1], fp[2]);
    let (c0, c1, c2, c3, c9) = (
        t.ci(fr, 0)?,
        t.ci(fr, 1)?,
        t.ci(fr, 2)?,
        t.ci(fr, 3)?,
        t.ci(fr, 9)?,
    );
    let i_m1 = t.pi(fr, PrimOp::Sub, &[base, c1])?;
    let i_0 = t.pi(fr, PrimOp::Add, &[base, c0])?;
    let i_1 = t.pi(fr, PrimOp::Add, &[c1, base])?;
    let i_2 = t.pi(fr, PrimOp::Add, &[base, c2])?;
    let i_9 = t.pi(fr, PrimOp::Add, &[base, c9])?;
    let lf0 = t.pf(fr, PrimOp::ArrayGet, &[af, i_m1], f_f64())?;
    let lf1 = t.pf(fr, PrimOp::ArrayGet, &[af, i_0], f_f64())?;
    let lf2 = t.pf(fr, PrimOp::ArrayGet, &[af, i_1], f_f64())?;
    let lf3 = t.pf(fr, PrimOp::ArrayGet, &[af, i_2], f_f64())?;
    let _lfg = t.pf(fr, PrimOp::ArrayGet, &[af, i_9], f_f64())?;
    let li0 = t.pf(fr, PrimOp::ArrayGet, &[ai, c0], f_int())?;
    let li1 = t.pf(fr, PrimOp::ArrayGet, &[ai, c1], f_int())?;
    let ai1 = t.pf(fr, PrimOp::ArraySet, &[ai, c0, li0], f_arr_i())?;
    let _ai2 = t.pf(fr, PrimOp::ArraySet, &[ai1, c1, li1], f_arr_i())?;
    let af1 = t.pf(fr, PrimOp::ArraySet, &[af, c0, lf0], f_arr_f())?;
    let af2 = t.pf(fr, PrimOp::ArraySet, &[af1, c1, lf1], f_arr_f())?;
    let af3 = t.pf(fr, PrimOp::ArraySet, &[af2, c2, lf2], f_arr_f())?;
    let af4 = t.pf(fr, PrimOp::ArraySet, &[af3, c3, lf3], f_arr_f())?;
    t.b.set_region_results(fr, &[af4])?;

    let m = t.b.finish();
    let plan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), false)?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::LoadF64 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::LoadI64 && p.lanes == 2)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::StoreF64 && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::StoreI64 && p.lanes == 2)
    );
    let crypto_plan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), true)?;
    assert!(crypto_plan.packs.iter().all(|p| !p.op.elem().is_float()));

    // Loop vectorizer accepts guarded ArraySet ElseHandle
    let mut tl = Tb::new();
    let (fl, fpl) = tl.entry("vec_set", &[f_arr_i(), f_int()])?;
    let z = tl.ci(fl, 0)?;
    let lfacts = [f_int(), f_arr_i()];
    let (lb, lp) = tl.reg(RegionKind::ThetaBody, &lfacts)?;
    let (li, la) = (lp[0], lp[1]);
    let (eb, ep) = tl.reg(RegionKind::ElseBody, &[f_arr_i(), f_int()])?;
    let c42 = tl.ci(eb, 42)?;
    let aset = tl.pf(eb, PrimOp::ArraySet, &[ep[0], ep[1], c42], f_arr_i())?;
    tl.b.set_region_results(eb, &[aset])?;
    let oob_f = EF::typed(ZirType::Atom(Some(tl.i.intern("outOfBounds"))));
    let (eh, ehp) = tl.reg(RegionKind::ElseHandler, &[oob_f, f_arr_i(), f_int()])?;
    tl.b.set_region_results(eh, &[ehp[1]])?;
    let la_next = tl.eh1(lb, eb, "outOfBounds", eh, &[la, li], f_arr_i())?;
    let lim = tl.ci(lb, 64)?;
    tl.close_iv(lb, li, 1, lim, &[la_next])?;
    let louts = tl.th(fl, lb, &[z, fpl[0]], &lfacts)?;
    tl.b.set_region_results(fl, &[louts[1]])?;
    let ml = tl.b.finish();
    let lp_res: LoopVecPlan = plan_module_loop_vectorization(
        &ml,
        None,
        SimdTargetSpec::avx2(),
        SimdElemKind::I64,
        false,
    )?;
    assert!(
        !lp_res.vectorized_loops.is_empty()
            || lp_res
                .rejected_loops
                .iter()
                .all(|r| r.reason != LoopVecRejectReason::UnsupportedControlOp)
    );
    let _: ValueId = louts[1];
    Ok(())
}

#[test]
fn cov_c_edge_paths_for_affine_licm_par_vec_and_slp() -> Res {
    // 1. Captured stride in affine SR (init=0, standalone + fused) -> covers stride_slots cache
    let mut t = Tb::new();
    let (fr, fp) = t.entry("cap_sr", &[f_int(), f_int(), f_int()])?;
    let (n, stride, base) = (fp[0], fp[1], fp[2]);
    let z0 = t.ci(fr, 0)?;
    let out = t.loop1(fr, 0, n, z0, f_int(), |t, b, k, acc| {
        let m1 = t.pi(b, PrimOp::Mul, &[k, stride])?;
        let m2 = t.pi(b, PrimOp::Mul, &[stride, k])?;
        let m2b = t.pi(b, PrimOp::Add, &[m2, base])?;
        let s1 = t.pi(b, PrimOp::Add, &[acc, m1])?;
        t.pi(b, PrimOp::Add, &[s1, m2b])
    })?;
    t.b.set_region_results(fr, &[out])?;
    let mut m = t.b.finish();
    assert!(strength_reduce_affine_ivs(&mut m)? >= 2);
    validate_module(&m)?;
    // Exercise config flags in optimize_loop_nests_with_config
    let off_cfg = LoopNestOptConfig {
        opt_level: OptLevel::Fast,
        ..LoopNestOptConfig::default()
    };
    assert!(!optimize_loop_nests_with_config(&m, &off_cfg).report.changed);

    // 2. Guarded load ElseBody capturing an outer Theta invariant directly (exts non-empty)
    let mut t2 = Tb::new();
    let (fr2, fp2) = t2.entry("ext_eh", &[f_arr_f(), f_int(), f_int()])?;
    let (arr, n2, idx_v) = (fp2[0], fp2[1], fp2[2]);
    let zf = cf64(&mut t2, fr2, 0.0)?;
    let z2 = t2.ci(fr2, 0)?;
    let tf2 = [f_int(), f_f64(), f_arr_f(), f_int()];
    let (jb2, jp2) = t2.reg(RegionKind::ThetaBody, &tf2)?;
    let (j2, acc2, ap2, ip2) = (jp2[0], jp2[1], jp2[2], jp2[3]);
    let ld = mk_eh_load(
        &mut t2,
        jb2,
        &[ap2],
        &[f_arr_f()],
        f_f64(),
        false,
        |_t, _eb, _ep| Ok(ip2),
    )?;
    let an2 = t2.pf(jb2, PrimOp::Add, &[acc2, ld], f_f64())?;
    t2.close_iv(jb2, j2, 1, n2, &[an2, ap2, ip2])?;
    let o2 = t2.th(fr2, jb2, &[z2, zf, arr, idx_v], &tf2)?;
    t2.b.set_region_results(fr2, &[o2[1]])?;
    let mut m2 = t2.b.finish();
    assert!(hoist_inner_loop_invariants(&mut m2)? >= 1);
    validate_module(&m2)?;

    // 3. par_vec_plan affine: non-invariant stride + Sub index
    let mut t3 = Tb::new();
    let (fr3, fp3) = t3.entry("pv_edge", &[f_arr_i(), f_int()])?;
    let z3 = t3.ci(fr3, 0)?;
    let tf3 = [f_int(), f_arr_i(), f_int()];
    let (jb3, jp3) = t3.reg(RegionKind::ThetaBody, &tf3)?;
    let (j3, a3, aff3) = (jp3[0], jp3[1], jp3[2]);
    let aff3_next = t3.pi(jb3, PrimOp::Add, &[aff3, j3])?;
    let c1 = t3.ci(jb3, 1)?;
    let sub_idx = t3.pi(jb3, PrimOp::Sub, &[j3, c1])?;
    let a3_next = t3.pf(jb3, PrimOp::ArraySet, &[a3, sub_idx, aff3], f_arr_i())?;
    t3.close_iv(jb3, j3, 1, fp3[1], &[a3_next, aff3_next])?;
    let o3 = t3.th(fr3, jb3, &[z3, fp3[0], z3], &tf3)?;
    t3.b.set_region_results(fr3, &[o3[1]])?;
    let m3 = t3.b.finish();
    let p3 = plan_loop_nest_par_vec(&m3, &LoopNestOptConfig::default());
    assert!(!p3.is_empty());

    // 4. slp_plan/mem: Bool ArrayGet/ArraySet + Mul index -> clean None / (Some(idx), 0)
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_arr_b = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let mut t4 = Tb::new();
    let (fr4, fp4) = t4.entry("slp_b", &[f_arr_b.clone(), f_arr_i(), f_int()])?;
    let c2 = t4.ci(fr4, 2)?;
    let mul_idx = t4.pi(fr4, PrimOp::Mul, &[fp4[2], c2])?;
    let bg = t4.pf(fr4, PrimOp::ArrayGet, &[fp4[0], mul_idx], f_bool)?;
    let bs = t4.pf(fr4, PrimOp::ArraySet, &[fp4[0], mul_idx, bg], f_arr_b)?;
    let _ig = t4.pf(fr4, PrimOp::ArrayGet, &[fp4[1], mul_idx], f_int())?;
    let add_nc = t4.pi(fr4, PrimOp::Add, &[fp4[2], fp4[2]])?;
    let sub_nc = t4.pi(fr4, PrimOp::Sub, &[fp4[2], fp4[2]])?;
    let _ig2 = t4.pf(fr4, PrimOp::ArrayGet, &[fp4[1], add_nc], f_int())?;
    let _ig3 = t4.pf(fr4, PrimOp::ArrayGet, &[fp4[1], sub_nc], f_int())?;
    t4.b.set_region_results(fr4, &[bs])?;
    let m4 = t4.b.finish();
    let sp4 = plan_module_slp_packs(&m4, SimdTargetSpec::avx2(), false)?;
    assert!(sp4.packs.is_empty());
    Ok(())
}
