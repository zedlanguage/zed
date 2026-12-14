//! Exhaustive unit tests for [`super`] (`iv_mod_sr`, `nested_licm`, `par_vec_plan`,
//! `signs`, `util`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder, NodeKind,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
    validate_module,
};

use crate::laws::OptLevel;
use crate::vectorize::{SimdElemKind, SimdTargetSpec};

use super::{
    DEFAULT_MIN_WORK_QUANTUM, LoopNestOptConfig, LoopParVecPlan, ParVecRejectReason,
    ThetaLoopPlanEntry, hoist_nested_invariant_reductions, optimize_loop_nests,
    optimize_loop_nests_with_config, plan_loop_nest_par_vec, strength_reduce_unit_stride_mods,
};

pub(super) type Res = Result<(), Box<dyn Error>>;
pub(super) type ZRes<T> = Result<T, ZirError>;
pub(super) type R = RegionId;
pub(super) type V = ValueId;
pub(super) type EF = EdgeFact;

pub(super) struct Tb {
    pub(super) b: ModuleBuilder,
    pub(super) i: Interner,
    pub(super) sp: Span,
}

impl Tb {
    pub(super) fn new() -> Self {
        Self {
            b: ModuleBuilder::new(),
            i: Interner::new(),
            sp: Span::synthetic(),
        }
    }
    pub(super) fn entry(&mut self, nm: &str, fs: &[EF]) -> ZRes<(R, Vec<V>)> {
        let specs: Vec<ParamSpec> = fs.iter().cloned().map(ps).collect();
        let (fid, r, pv) = self
            .b
            .begin_function(self.i.intern(nm), &specs, true, self.sp)?;
        self.b.set_entry(fid);
        Ok((r, pv))
    }
    pub(super) fn ci(&mut self, r: R, v: i64) -> ZRes<V> {
        Ok(self
            .b
            .emit_const(r, ConstVal::Int(Int::from(v)), dom_iv(v, v), self.sp)?
            .1)
    }
    pub(super) fn pi(&mut self, r: R, op: PrimOp, ins: &[V]) -> ZRes<V> {
        Ok(self.b.emit_prim(r, op, ins, f_int(), self.sp)?.1)
    }
    pub(super) fn pb(&mut self, r: R, op: PrimOp, ins: &[V]) -> ZRes<V> {
        Ok(self.b.emit_prim(r, op, ins, f_bool(), self.sp)?.1)
    }
    pub(super) fn pf(&mut self, r: R, op: PrimOp, ins: &[V], f: EF) -> ZRes<V> {
        Ok(self.b.emit_prim(r, op, ins, f, self.sp)?.1)
    }
    pub(super) fn reg(&mut self, k: RegionKind, fs: &[EF]) -> ZRes<(R, Vec<V>)> {
        let specs: Vec<ParamSpec> = fs.iter().cloned().map(ps).collect();
        self.b.create_region(k, &specs)
    }
    pub(super) fn th(&mut self, r: R, b: R, ins: &[V], f: &[EF]) -> ZRes<Vec<V>> {
        Ok(self.b.emit_theta(r, b, ins, f, self.sp)?.1)
    }
    pub(super) fn gm(&mut self, r: R, s: V, fw: &[V], br: &[R], f: &[EF]) -> ZRes<Vec<V>> {
        Ok(self.b.emit_gamma(r, s, fw, br, f, self.sp)?.1)
    }
    pub(super) fn eh1(&mut self, r: R, eb: R, at: &str, eh: R, ins: &[V], f: EF) -> ZRes<V> {
        let arms = [ElseArm {
            atom: self.i.intern(at),
            handler: eh,
        }];
        Ok(self
            .b
            .emit_else_handle(r, eb, &arms, None, ins, &[f], self.sp)?
            .1[0])
    }
    pub(super) fn close_iv(&mut self, b: R, iv: V, st: i64, lim: V, tail: &[V]) -> ZRes<()> {
        let s = self.ci(b, st)?;
        let iv_n = self.pi(b, PrimOp::Add, &[iv, s])?;
        let cont = self.pb(b, PrimOp::Lt, &[iv_n, lim])?;
        let mut res = vec![cont, iv_n];
        res.extend_from_slice(tail);
        self.b.set_region_results(b, &res)
    }
    pub(super) fn loop1<F>(&mut self, par: R, iv0: i64, lim: V, init: V, sf: EF, f: F) -> ZRes<V>
    where
        F: FnOnce(&mut Self, R, V, V) -> ZRes<V>,
    {
        let pfacts = [dom_iv(iv0, 1000), sf];
        let (b, p) = self.reg(RegionKind::ThetaBody, &pfacts)?;
        let next = f(self, b, p[0], p[1])?;
        self.close_iv(b, p[0], 1, lim, &[next])?;
        let c0 = self.ci(par, iv0)?;
        Ok(self.th(par, b, &[c0, init], &pfacts)?[1])
    }
}

pub(super) fn f_int() -> EF {
    EF::typed(ZirType::Int)
}
pub(super) fn f_bool() -> EF {
    EF::typed(ZirType::Bool)
}
pub(super) fn f_unit() -> EF {
    EF::typed(ZirType::Unit)
}
pub(super) fn f_arr_i() -> EF {
    EF::typed(ZirType::Array(Box::new(ZirType::Int)))
}
pub(super) fn ps(fact: EF) -> ParamSpec {
    ParamSpec { name: None, fact }
}
pub(super) fn dom_iv(lo: i64, hi: i64) -> EF {
    EF::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}
pub(super) fn count_in_thetas(m: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    m.regions
        .as_slice()
        .iter()
        .filter(|r| r.kind == RegionKind::ThetaBody)
        .flat_map(|r| r.nodes.iter())
        .filter(|&&n| m.nodes.get(n).is_some_and(|nd| pred(nd.kind)))
        .count()
}
pub(super) fn n_nested_thetas(m: &ZirModule) -> usize {
    count_in_thetas(m, |k| matches!(k, NodeKind::Theta { .. }))
}
pub(super) fn n_inner_mods(m: &ZirModule) -> usize {
    count_in_thetas(m, |k| k == NodeKind::Prim(PrimOp::Mod))
}
pub(super) fn has_plan(ps: &[ThetaLoopPlanEntry], p: LoopParVecPlan) -> bool {
    ps.iter().any(|e| e.plan == p)
}
pub(super) fn has_rej(ps: &[ThetaLoopPlanEntry], reason: ParVecRejectReason) -> bool {
    has_plan(ps, LoopParVecPlan::Rejected { reason })
}

pub(super) fn add_mod_loop(t: &mut Tb, par: R, args: [V; 3], base: Option<V>, mf: EF) -> ZRes<V> {
    let [init_acc, n_val, u_val] = args;
    let pfacts = [dom_iv(0, 10_000), mf.clone(), f_int()];
    let (ib, ip) = t.reg(RegionKind::ThetaBody, &pfacts)?;
    let (_, jp) = t.b.emit_load_param(ib, 0, dom_iv(0, 10_000), t.sp)?;
    let lhs = match base {
        None => jp,
        Some(bv) => t.pi(ib, PrimOp::Add, &[bv, jp])?,
    };
    let rem = t.pf(ib, PrimOp::Mod, &[lhs, ip[2]], mf.clone())?;
    let acc_n = t.pf(ib, PrimOp::Add, &[ip[1], rem], mf)?;
    t.close_iv(ib, jp, 1, n_val, &[acc_n, ip[2]])?;
    let res =
        t.b.module()
            .regions
            .get(ib)
            .map_or_else(Vec::new, |r| r.results.clone());
    t.b.emit_return(ib, &res, t.sp)?;
    let z0 = t.ci(par, 0)?;
    Ok(t.th(par, ib, &[z0, init_acc, u_val], &pfacts)?[1])
}

#[test]
fn loops_u_hoists_invariant_inner_reduction_and_eliminates_inner_mod() -> Res {
    let mut t = Tb::new();
    let dz = t.i.intern("divByZero");
    let mf = EF::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(dz))]));
    let (root, pv) = t.entry("lp", &[f_arr_i(), dom_iv(1, 1000), dom_iv(1, 999)])?;
    let out = t.loop1(root, 0, pv[1], pv[0], f_arr_i(), |t, ob, iv, arr| {
        let ai = t.pi(ob, PrimOp::ArrayGet, &[arr, iv])?;
        let sum_v = add_mod_loop(t, ob, [ai, pv[1], pv[2]], None, mf)?;
        t.pf(ob, PrimOp::ArraySet, &[arr, iv, sum_v], f_arr_i())
    })?;
    t.b.set_region_results(root, &[out])?;
    let m = t.b.finish();
    assert_eq!((n_nested_thetas(&m), n_inner_mods(&m)), (1, 1));
    assert!(!optimize_loop_nests(&m, OptLevel::Fast).report.changed);

    let opt = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&opt.module)?;
    let r = &opt.report;
    assert_eq!(
        (r.nested_reductions_hoisted, r.iv_mod_strength_reduced),
        (1, 1)
    );
    assert_eq!((r.data_parallel_loops, r.simd_reduction_loops), (1, 1));
    assert_eq!(
        (n_nested_thetas(&opt.module), n_inner_mods(&opt.module)),
        (0, 0)
    );
    let sr = LoopParVecPlan::SimdReduction {
        lanes: 2,
        has_wrap_rem: true,
        parallel_chunks: 4,
    };
    let dp = LoopParVecPlan::DataParallel {
        lanes: 2,
        parallel_chunks: 4,
        min_work_quantum: DEFAULT_MIN_WORK_QUANTUM,
    };
    assert!(has_plan(&opt.plans, sr) && has_plan(&opt.plans, dp));
    Ok(())
}

#[test]
fn unrefined_divisor_unswitches_and_dependent_ij_refuses_licm_but_strength_reduces() -> Res {
    let mut t = Tb::new();
    let (root, pv) = t.entry("dep", &[f_arr_i(), dom_iv(1, 500), f_int()])?;
    let out = t.loop1(root, 0, pv[1], pv[0], f_arr_i(), |t, ob, iv, arr| {
        let ai = t.pi(ob, PrimOp::ArrayGet, &[arr, iv])?;
        let sum_v = add_mod_loop(t, ob, [ai, pv[1], pv[2]], Some(iv), f_int())?;
        t.pf(ob, PrimOp::ArraySet, &[arr, iv, sum_v], f_arr_i())
    })?;
    t.b.set_region_results(root, &[out])?;
    let mut m = t.b.finish();

    assert_eq!(hoist_nested_invariant_reductions(&mut m, false)?, 0);
    assert_eq!(strength_reduce_unit_stride_mods(&mut m)?, 1);
    assert_eq!(n_inner_mods(&m), 0);

    let cfg = LoopNestOptConfig {
        no_threads: true,
        ..LoopNestOptConfig::default()
    };
    let opt = optimize_loop_nests_with_config(&m, &cfg);
    assert_eq!(cfg.effective_parallel_chunks(), 1);
    let dp1 = LoopParVecPlan::DataParallel {
        lanes: 2,
        parallel_chunks: 1,
        min_work_quantum: DEFAULT_MIN_WORK_QUANTUM,
    };
    assert!(has_plan(&opt.plans, dp1));
    Ok(())
}

#[test]
fn while_gamma_and_zero_trip_outer_guarded_hoisting_and_else_mod_sr() -> Res {
    let mut t = Tb::new();
    let dz_f = EF::typed(ZirType::Atom(Some(t.i.intern("divByZero"))));
    let (root, pv) = t.entry("wg", &[dom_iv(0, 100), f_int()])?;
    let z0 = t.ci(root, 0)?;
    let out = t.loop1(root, 0, pv[0], z0, f_int(), |t, ob, iv, acc| {
        let cz = t.ci(ob, 0)?;
        let enter_p = t.pb(ob, PrimOp::Lt, &[cz, pv[0]])?;
        let wfacts = [dom_iv(0, 100), f_int(), f_unit()];
        let (bz, p_bz) = t.reg(RegionKind::GammaBranch, &wfacts)?;
        t.b.set_region_results(bz, &p_bz)?;
        let (br, p_br) = t.reg(RegionKind::GammaBranch, &wfacts)?;
        let (ib, ip) = t.reg(RegionKind::ThetaBody, &wfacts)?;
        let c7 = t.ci(ib, 7)?;
        let (eh_b, _) = t.reg(RegionKind::ElseBody, &[])?;
        let eh_m = t.pi(eh_b, PrimOp::Mod, &[ip[0], c7])?;
        t.b.set_region_results(eh_b, &[eh_m])?;
        let (eh_h, _) = t.reg(RegionKind::ElseHandler, &[dz_f])?;
        let hz0 = t.ci(eh_h, 0)?;
        t.b.set_region_results(eh_h, &[hz0])?;
        let sm = t.eh1(ib, eh_b, "divByZero", eh_h, &[], f_int())?;
        let iacc = t.pi(ib, PrimOp::Add, &[sm, ip[1]])?;
        t.close_iv(ib, ip[0], 1, pv[0], &[iacc, ip[2]])?;
        let th_o = t.th(br, ib, &p_br, &wfacts)?;
        t.b.set_region_results(br, &th_o)?;
        let (_, u_unit) = t.b.emit_const(ob, ConstVal::Unit, f_unit(), t.sp)?;
        let wg_o = t.gm(ob, enter_p, &[cz, cz, u_unit], &[bz, br], &wfacts)?;

        let g_pred = t.pb(ob, PrimOp::Lt, &[iv, pv[0]])?;
        let (g_exit, _) = t.reg(RegionKind::GammaBranch, &[])?;
        t.b.set_region_results(g_exit, &[acc])?;
        let (g_step, _) = t.reg(RegionKind::GammaBranch, &[])?;
        let s2 = add_mod_loop(t, g_step, [acc, pv[0], pv[1]], None, f_int())?;
        t.b.set_region_results(g_step, &[s2])?;
        let g_o = t.gm(ob, g_pred, &[], &[g_exit, g_step], &[f_int()])?;
        t.pi(ob, PrimOp::Add, &[wg_o[1], g_o[0]])
    })?;
    t.b.set_region_results(root, &[out])?;

    let opt = optimize_loop_nests(&t.b.finish(), OptLevel::Release);
    validate_module(&opt.module)?;
    let r = &opt.report;
    assert_eq!(r.nested_reductions_hoisted, 2);
    assert_eq!(r.nested_zero_trip_guarded, 1);
    assert_eq!(r.iv_mod_strength_reduced, 2);
    assert_eq!(r.iv_mod_guarded_unswitched, 1);
    assert_eq!(n_inner_mods(&opt.module), 0);
    Ok(())
}

#[test]
fn negative_controls_cryptosafe_cross_iter_and_else_sign() -> Res {
    let mut t = Tb::new();
    let cspecs = [ps(dom_iv(1, 16)), ps(dom_iv(2, 8))];
    let (cfid, croot, cpv) = t.b.begin_function(t.i.intern("cfn"), &cspecs, true, t.sp)?;
    t.b.record_cryptosafe(cfid);
    let cz0 = t.ci(croot, 0)?;
    let csum = add_mod_loop(&mut t, croot, [cz0, cpv[0], cpv[1]], None, f_int())?;
    t.b.set_region_results(croot, &[csum])?;

    let (root, pv) = t.entry("neg1", &[f_arr_i(), dom_iv(2, 32), f_int()])?;
    let z0 = t.ci(root, 0)?;
    let dep_arr = t.loop1(root, 1, pv[1], pv[0], f_arr_i(), |t, b, iv, arr| {
        let dc1 = t.ci(b, 1)?;
        let im1 = t.pi(b, PrimOp::Sub, &[iv, dc1])?;
        let prev = t.pi(b, PrimOp::ArrayGet, &[arr, im1])?;
        let dval = t.pi(b, PrimOp::Add, &[prev, dc1])?;
        t.pf(b, PrimOp::ArraySet, &[arr, iv, dval], f_arr_i())
    })?;
    let push_arr = t.loop1(root, 0, pv[1], dep_arr, f_arr_i(), |t, b, iv, arr| {
        t.pf(b, PrimOp::ArrayPush, &[arr, iv], f_arr_i())
    })?;
    let ehs_o = add_else_set_and_sign_loops(&mut t, root, [z0, push_arr, pv[1], pv[2]])?;
    t.b.set_region_results(root, &[ehs_o])?;

    let opt = optimize_loop_nests(&t.b.finish(), OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(opt.report.cryptosafe_skipped, 1);
    assert_eq!(opt.report.iv_mod_guarded_unswitched, 0);
    assert!(has_rej(&opt.plans, ParVecRejectReason::CryptosafeRegion));
    assert!(has_rej(
        &opt.plans,
        ParVecRejectReason::CrossIterationDependence
    ));
    Ok(())
}

#[test]
fn negative_controls_float_approx_scalar_and_rejected() -> Res {
    let mut t = Tb::new();
    let psym = t.i.intern("out_p");
    let f_st = EF::typed(ZirType::State(psym));
    let (root, pv) = t.entry("neg2", &[dom_iv(2, 32), f_st.clone()])?;
    let z0 = t.ci(root, 0)?;
    let _ = add_nested_float_loops(&mut t, root, pv[0])?;

    let (s2_b, s2_p) = t.reg(RegionKind::ThetaBody, &[dom_iv(0, 32)])?;
    t.close_iv(s2_b, s2_p[0], 2, pv[0], &[])?;
    let _ = t.th(root, s2_b, &[z0], &[dom_iv(0, 32)])?;

    let _ = t.loop1(root, 0, pv[0], z0, f_int(), |t, b, iv, acc| {
        let c3 = t.ci(b, 3)?;
        let q = t.pi(b, PrimOp::Div, &[iv, c3])?;
        t.pi(b, PrimOp::Add, &[acc, q])
    })?;
    let st_out = t.loop1(root, 0, pv[0], pv[1], f_st.clone(), |t, b, iv, st| {
        Ok(t.b
            .emit_port_call(b, psym, PortOp::Push, &[st, iv], &[f_st], t.sp)?
            .1[0])
    })?;
    t.b.set_region_results(root, &[st_out])?;

    let m = t.b.finish();
    let strict = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&strict.module)?;
    assert_eq!(strict.report.nested_reductions_hoisted, 0);
    for r in [
        ParVecRejectReason::StrictIeeeFloatReduction,
        ParVecRejectReason::MissingUnitStrideIv,
        ParVecRejectReason::UnsupportedSimdStepOp,
        ParVecRejectReason::ImpureOrUnsupportedControl,
    ] {
        assert!(has_rej(&strict.plans, r));
    }

    let approx_cfg = LoopNestOptConfig {
        approx_float: true,
        ..LoopNestOptConfig::default()
    };
    let approx = optimize_loop_nests_with_config(&m, &approx_cfg);
    validate_module(&approx.module)?;
    assert_eq!(approx.report.nested_reductions_hoisted, 2);
    for (ek, ln) in [(SimdElemKind::F64, 2), (SimdElemKind::F32, 4)] {
        let p = LoopParVecPlan::SimdReduction {
            lanes: ln,
            has_wrap_rem: false,
            parallel_chunks: 1,
        };
        assert!(approx.plans.iter().any(|e| e.elem == ek && e.plan == p));
    }
    let sc = LoopNestOptConfig {
        target: SimdTargetSpec::scalar_only(),
        parallel_workers: 1,
        ..approx_cfg
    };
    assert!(has_rej(
        &plan_loop_nest_par_vec(&approx.module, &sc),
        ParVecRejectReason::ScalarOnlyTarget
    ));
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(99));
    assert!(!optimize_loop_nests(&bad, OptLevel::Release).report.changed);
    Ok(())
}

fn add_else_set_and_sign_loops(t: &mut Tb, root: R, args: [V; 4]) -> ZRes<V> {
    let [z0, arr_in, n_val, u_val] = args;
    let oob_f = EF::typed(ZirType::Atom(Some(t.i.intern("indexOutOfBounds"))));
    let (eb, ebp) = t.reg(RegionKind::ElseBody, &[f_arr_i(), dom_iv(0, 1000)])?;
    let ev = t.pi(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]])?;
    let es = t.pf(eb, PrimOp::ArraySet, &[ebp[0], ebp[1], ev], f_arr_i())?;
    t.b.set_region_results(eb, &[es])?;
    let (eh, ehp) = t.reg(
        RegionKind::ElseHandler,
        &[oob_f, f_arr_i(), dom_iv(0, 1000)],
    )?;
    t.b.set_region_results(eh, &[ehp[1]])?;
    let ehs_o = t.loop1(root, 0, n_val, arr_in, f_arr_i(), |t, b, iv, arr| {
        t.eh1(b, eb, "indexOutOfBounds", eh, &[arr, iv], f_arr_i())
    })?;

    let z_lt_u = t.pb(root, PrimOp::Lt, &[z0, u_val])?;
    let (gf, gfp) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let gsum = add_mod_loop(t, gt, [z0, n_val, gtp[0]], None, f_int())?;
    t.b.set_region_results(gt, &[gsum])?;
    let _ = t.gm(root, z_lt_u, &[u_val], &[gf, gt], &[f_int()])?;
    Ok(ehs_o)
}

fn add_nested_float_loops(t: &mut Tb, root: R, n_val: V) -> ZRes<V> {
    let (f64_f, f32_f, z0) = (
        EF::typed(ZirType::F64),
        EF::typed(ZirType::F32),
        t.ci(root, 0)?,
    );
    let (_, fz64) = t.b.emit_const(
        root,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        f64_f.clone(),
        t.sp,
    )?;
    let (_, fz32) = t.b.emit_const(
        root,
        ConstVal::F32(zed_num::CanonF32::new(0.0)),
        f32_f.clone(),
        t.sp,
    )?;
    let ofacts = [dom_iv(0, 32), f64_f.clone(), f32_f.clone()];
    let (ob, op) = t.reg(RegionKind::ThetaBody, &ofacts)?;
    let s64 = t.loop1(ob, 0, n_val, op[1], f64_f.clone(), |t, b, _, acc| {
        let (_, step) = t.b.emit_const(
            b,
            ConstVal::F64(zed_num::CanonF64::new(1.5)),
            f64_f.clone(),
            t.sp,
        )?;
        t.pf(b, PrimOp::Add, &[acc, step], f64_f)
    })?;
    let s32 = t.loop1(ob, 0, n_val, op[2], f32_f.clone(), |t, b, _, acc| {
        let (_, step) = t.b.emit_const(
            b,
            ConstVal::F32(zed_num::CanonF32::new(2.0)),
            f32_f.clone(),
            t.sp,
        )?;
        t.pf(b, PrimOp::Add, &[acc, step], f32_f)
    })?;
    t.close_iv(ob, op[0], 1, n_val, &[s64, s32])?;
    Ok(t.th(root, ob, &[z0, fz64, fz32], &ofacts)?[1])
}
