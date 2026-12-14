//! Audit coverage for `online_reduce_fuse`, `vmap_batch_lift`, and `ml_view`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::vmap_batch_lift::{
    BatchLiftConfig, ScanUnits, plan_batch_lifts, plan_scan_checkpoints,
};
use zed_span::Span;
use zed_zir::ml_kernel::{LiftDecision, PhysDim, ReduceChainKind, ReduceSchedule};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirAdKind, ZirAdSite, ZirType,
};

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_f_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn emit_push_builder(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    n: ValueId,
    z0: ValueId,
) -> ValueId {
    let (_, ea) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ea");
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("pb");
    let (_, p1) = b
        .emit_const(pb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("p1");
    let (_, pni) = b
        .emit_prim(pb, PrimOp::Add, &[pp[0], p1], int_f(), sp())
        .expect("pni");
    let (_, pc) = b
        .emit_prim(pb, PrimOp::Lt, &[pni, n], bool_f(), sp())
        .expect("pc");
    let (_, pv) = b
        .emit_prim(pb, PrimOp::ArrayGet, &[src, pp[0]], f64_f(), sp())
        .expect("pv");
    let (_, pu) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pv], arr_f_f(), sp())
        .expect("pu");
    b.set_region_results(pb, &[pc, pni, pu]).expect("pbr");
    b.emit_theta(rid, pb, &[z0, ea], &[int_f(), arr_f_f()], sp())
        .expect("pth")
        .1[1]
}

fn emit_max_consumer(
    b: &mut ModuleBuilder,
    rid: RegionId,
    buf: ValueId,
    n: ValueId,
    z0: ValueId,
    f0: ValueId,
) -> ValueId {
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("c1");
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, n], bool_f(), sp())
        .expect("c");
    let (_, v) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[buf, tp[0]], f64_f(), sp())
        .expect("v");
    let (_, pred) = b
        .emit_prim(tb, PrimOp::Gt, &[v, tp[1]], bool_f(), sp())
        .expect("gt");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[tp[1]]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[v]).expect("g1r");
    let (_, gm) = b
        .emit_gamma(tb, pred, &[], &[g0, g1], &[f64_f()], sp())
        .expect("gm");
    b.set_region_results(tb, &[cond, ni, gm[0]]).expect("c1r");
    b.emit_theta(rid, tb, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("c1th")
        .1[1]
}

fn emit_sum_consumer(
    b: &mut ModuleBuilder,
    rid: RegionId,
    buf: ValueId,
    n: ValueId,
    z0: ValueId,
    f0: ValueId,
    shift_exp: Option<(ValueId, FuncId)>,
) -> ValueId {
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("sc");
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, n], bool_f(), sp())
        .expect("c");
    let (_, v) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[buf, tp[0]], f64_f(), sp())
        .expect("v");
    let term = if let Some((mx, exp_fid)) = shift_exp {
        let (_, d) = b
            .emit_prim(tb, PrimOp::Sub, &[v, mx], f64_f(), sp())
            .expect("d");
        b.emit_apply(tb, ApplyTarget::Direct(exp_fid), &[d], &[f64_f()], sp())
            .expect("ev")
            .1[0]
    } else {
        v
    };
    let (_, ns) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], term], f64_f(), sp())
        .expect("s");
    b.set_region_results(tb, &[cond, ni, ns]).expect("sr");
    b.emit_theta(rid, tb, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("sth")
        .1[1]
}

#[test]
fn online_reduce_fuse_covers_independent_softmax_and_epilogue_norm() {
    let mut interner = Interner::new();
    let exp_sym = interner.intern("exp");
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (exp_fid, exp_rid, exp_p) = b
        .begin_function(exp_sym, &[ParamSpec::new(f64_f())], true, sp())
        .expect("exp");
    b.set_region_results(exp_rid, &[exp_p[0]]).expect("er");

    let (mfid, rid, mp) = b
        .begin_function(
            main_sym,
            &[
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("main");
    let (_, z0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let buf = emit_push_builder(&mut b, rid, mp[0], mp[2], z0);
    let max_v = emit_max_consumer(&mut b, rid, buf, mp[2], z0, f0);
    let sm_v = emit_sum_consumer(&mut b, rid, buf, mp[2], z0, f0, Some((max_v, exp_fid)));
    // Independent pair over mp[0]
    let ind_v = emit_sum_consumer(&mut b, rid, mp[0], mp[2], z0, f0, None);
    // EpilogueNorm pair over mp[1] (level-0 sum, level-1 uses level-0 sum without max)
    let ep0 = emit_sum_consumer(&mut b, rid, mp[1], mp[2], z0, f0, None);
    let ep1 = emit_sum_consumer(&mut b, rid, mp[1], mp[2], z0, f0, Some((ep0, exp_fid)));
    let (_, r1) = b
        .emit_prim(rid, PrimOp::Add, &[sm_v, ind_v], f64_f(), sp())
        .expect("r1");
    let (_, r2) = b
        .emit_prim(rid, PrimOp::Add, &[r1, ep1], f64_f(), sp())
        .expect("r2");
    b.set_region_results(rid, &[r2]).expect("mr");
    b.set_entry(mfid);
    let m = b.finish();

    let cfg_on = ReduceFuseConfig {
        allow_online_rescale: true,
        ..ReduceFuseConfig::default()
    };
    let rep = plan_reduce_fusion(&m, Some(&interner), &cfg_on).expect("red");
    assert!(rep.plans.iter().any(|p| {
        p.kind == ReduceChainKind::SoftmaxWeighted && p.schedule == ReduceSchedule::OnlineRescale
    }));
    assert!(
        rep.plans
            .iter()
            .any(|p| p.kind == ReduceChainKind::Independent)
    );
    assert!(rep.plans.iter().any(|p| {
        p.kind == ReduceChainKind::EpilogueNorm && p.schedule == ReduceSchedule::LeveledBuffered
    }));
    let rep2 = plan_reduce_fusion(&m, None, &ReduceFuseConfig::default()).expect("red2");
    assert!(
        rep2.plans
            .iter()
            .any(|p| p.schedule == ReduceSchedule::LeveledRemat)
    );
}

fn build_batch_nest(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr: ValueId,
    n: ValueId,
    inner_unit: bool,
    outer_builder: bool,
) -> ValueId {
    let (_, z0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (_, ea) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ea");
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(if outer_builder { arr_f_f() } else { f64_f() }),
            ],
        )
        .expect("ob");
    let (_, o1) = b
        .emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o1");
    let (_, oni) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], o1], int_f(), sp())
        .expect("oni");
    let (_, oc) = b
        .emit_prim(ob, PrimOp::Lt, &[oni, n], bool_f(), sp())
        .expect("oc");
    let (_, oz0) = b
        .emit_const(ob, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("oz0");
    let (_, of0) = b
        .emit_const(ob, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("of0");
    let (ib, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("ib");
    let (_, i1) = b
        .emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("i1");
    let (_, ini) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], i1], int_f(), sp())
        .expect("ini");
    let (_, ic) = b
        .emit_prim(ib, PrimOp::Lt, &[ini, n], bool_f(), sp())
        .expect("ic");
    let (_, c16) = b
        .emit_const(ib, ConstVal::Int(Int::from(16_i64)), int_f(), sp())
        .expect("c16");
    let (lhs, rhs) = if inner_unit {
        (
            b.emit_prim(ib, PrimOp::Mul, &[op[0], c16], int_f(), sp())
                .expect("m")
                .1,
            ip[0],
        )
    } else {
        (
            b.emit_prim(ib, PrimOp::Mul, &[ip[0], c16], int_f(), sp())
                .expect("m")
                .1,
            op[0],
        )
    };
    let (_, idx) = b
        .emit_prim(ib, PrimOp::Add, &[lhs, rhs], int_f(), sp())
        .expect("idx");
    let (_, v) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[arr, idx], f64_f(), sp())
        .expect("v");
    let (_, s) = b
        .emit_prim(ib, PrimOp::Add, &[ip[1], v], f64_f(), sp())
        .expect("s");
    b.set_region_results(ib, &[ic, ini, s]).expect("ibr");
    let (_, iout) = b
        .emit_theta(ob, ib, &[oz0, of0], &[int_f(), f64_f()], sp())
        .expect("ith");
    if outer_builder {
        let (_, pu) = b
            .emit_prim(ob, PrimOp::ArrayPush, &[op[1], iout[1]], arr_f_f(), sp())
            .expect("pu");
        b.set_region_results(ob, &[oc, oni, pu]).expect("obr");
        let (_, oout) = b
            .emit_theta(rid, ob, &[z0, ea], &[int_f(), arr_f_f()], sp())
            .expect("oth");
        let (_, len) = b
            .emit_prim(rid, PrimOp::ArrayLen, &[oout[1]], int_f(), sp())
            .expect("len");
        b.emit_prim(rid, PrimOp::CastToF64, &[len], f64_f(), sp())
            .expect("cf")
            .1
    } else {
        let (_, s2) = b
            .emit_prim(ob, PrimOp::Add, &[op[1], iout[1]], f64_f(), sp())
            .expect("s2");
        b.set_region_results(ob, &[oc, oni, s2]).expect("obr2");
        b.emit_theta(rid, ob, &[z0, f0], &[int_f(), f64_f()], sp())
            .expect("oth2")
            .1[1]
    }
}

fn ad_site(
    func: FuncId,
    primal_func: FuncId,
    kind: ZirAdKind,
    steps: Option<usize>,
    checkpoints: Option<usize>,
) -> ZirAdSite {
    ZirAdSite {
        func,
        primal_func,
        kind,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints,
        steps,
        lowered: false,
    }
}

#[test]
fn vmap_batch_lift_and_scan_checkpoints_cover_all_paths() {
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(arr_f_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("f0");
    let a = build_batch_nest(&mut b, r0, p0[0], p0[1], true, true);
    let b2 = build_batch_nest(&mut b, r0, p0[0], p0[1], false, true);
    let c = build_batch_nest(&mut b, r0, p0[0], p0[1], true, false);
    let (_, ab) = b
        .emit_prim(r0, PrimOp::Add, &[a, b2], f64_f(), sp())
        .expect("ab");
    let (_, abc) = b
        .emit_prim(r0, PrimOp::Add, &[ab, c], f64_f(), sp())
        .expect("abc");
    b.set_region_results(r0, &[abc]).expect("r0");
    b.set_entry(f0);

    let (f1, r1, _) = b.begin_function(SymId(2), &[], true, sp()).expect("f1");
    let (_, z0) = b
        .emit_const(r1, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z");
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o");
    let (_, lim) = b
        .emit_const(tb, ConstVal::Int(Int::from(64_i64)), int_f(), sp())
        .expect("lim");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, lim], bool_f(), sp())
        .expect("lt");
    b.set_region_results(tb, &[cond, ni]).expect("tbr");
    let (_, tout) = b.emit_theta(r1, tb, &[z0], &[int_f()], sp()).expect("th");
    b.set_region_results(r1, &[tout[0]]).expect("r1r");

    let (f2, r2, _) = b.begin_function(SymId(3), &[], true, sp()).expect("f2");
    let (_, z2) = b
        .emit_const(r2, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("z2");
    b.set_region_results(r2, &[z2]).expect("r2r");

    let mut m = b.finish();
    let cfg = BatchLiftConfig::default();
    let rep = plan_batch_lifts(&m, &cfg).expect("lift");
    assert_eq!(rep.plans.len(), 2);
    assert!(
        rep.plans
            .iter()
            .any(|p| p.decision == LiftDecision::KeepContiguous)
    );
    assert!(
        rep.plans
            .iter()
            .any(|p| p.decision == LiftDecision::LiftInward)
    );

    m.ad_sites
        .push(ad_site(f0, f0, ZirAdKind::Jvp, Some(10), None));
    m.ad_sites
        .push(ad_site(f0, f2, ZirAdKind::Vjp, Some(10), None));
    m.ad_sites
        .push(ad_site(f0, f0, ZirAdKind::Vjp, Some(32), Some(4)));
    m.ad_sites
        .push(ad_site(f1, f1, ZirAdKind::Grad, None, None));
    let units = [ScanUnits {
        func: f0,
        state_in: PhysDim::ONE,
        state_out: PhysDim::ONE,
        objective: PhysDim::ONE,
        param: PhysDim::ONE,
    }];
    let sc = plan_scan_checkpoints(&m, &cfg, &units).expect("scan");
    assert_eq!(sc.plans.len(), 2);
    assert_eq!(sc.plans[0].steps, 32);
    assert_eq!(sc.plans[1].steps, 64);
}
