//! Targeted Wave O21 coverage tests (Part B): `ssa_flat_mut_licm.rs`, `ssa_flat_vec.rs`,
//! `ssa_theta_dispatch.rs`, and `ssa_theta_thread.rs`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirType,
};

use crate::OptLevel;
use crate::jit::{JitConfig, JitModule};
use crate::ssa_theta_dispatch::{const_bool, const_int};

fn sp() -> Span {
    Span::synthetic()
}

fn closed_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn run_jit_entry(zir: &zed_zir::ZirModule) -> i64 {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let eng = JitModule::compile(zir, &rc, cfg).expect("jit compile");
    let mut ctx = RtContext::default();
    let w = eng.call_entry_owned(&mut ctx).expect("jit run");
    w.as_int().expect("small int")
}

#[test]
fn covers_flat_mut_licm_early_exit_i64_f64_and_nested_restore() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let i_small = closed_int(0, 8);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));

    let (fid, rid, _) = b
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("main");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), i_small.clone(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), i_small.clone(), sp())
        .expect("c1");
    let (_, c4) = b
        .emit_const(rid, ConstVal::Int(Int::from(4)), i_small.clone(), sp())
        .expect("c4");
    let (_, f1) = b
        .emit_const(rid, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), sp())
        .expect("f1");
    let (_, a_i0) = b
        .emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[c0, c0, c0, c0],
            arr_i.clone(),
            sp(),
        )
        .expect("ai0");
    let (_, a_f0) = b
        .emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[f1, f1, f1, f1],
            arr_f.clone(),
            sp(),
        )
        .expect("af0");

    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(i_small.clone()),
                ParamSpec::new(arr_i.clone()),
                ParamSpec::new(arr_f.clone()),
            ],
        )
        .expect("tb");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[tp[0], c4], bool_f.clone(), sp())
        .expect("lt");

    let (b0, b0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(i_small.clone()),
                ParamSpec::new(arr_i.clone()),
                ParamSpec::new(arr_f.clone()),
            ],
        )
        .expect("b0");
    let (_, c_false) = b
        .emit_const(b0, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    b.set_region_results(b0, &[c_false, b0p[0], b0p[1], b0p[2]])
        .expect("rb0");

    let (b1, b1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(i_small.clone()),
                ParamSpec::new(arr_i.clone()),
                ParamSpec::new(arr_f.clone()),
            ],
        )
        .expect("b1");
    let (_, lp_ai) = b
        .emit_load_param(b1, 1, arr_i.clone(), sp())
        .expect("lp_ai");
    let (_, g_i) = b
        .emit_prim(b1, PrimOp::ArrayGet, &[lp_ai, b1p[0]], int_f.clone(), sp())
        .expect("gi");
    let (_, add_i) = b
        .emit_prim(b1, PrimOp::Add, &[g_i, c1], int_f.clone(), sp())
        .expect("addi");
    let (_, s_i) = b
        .emit_prim(
            b1,
            PrimOp::ArraySet,
            &[lp_ai, b1p[0], add_i],
            arr_i.clone(),
            sp(),
        )
        .expect("si");
    let (_, g_f) = b
        .emit_prim(b1, PrimOp::ArrayGet, &[b1p[2], b1p[0]], f64_f.clone(), sp())
        .expect("gf");
    let (_, add_f) = b
        .emit_prim(b1, PrimOp::Add, &[g_f, f1], f64_f.clone(), sp())
        .expect("addf");
    let (_, s_f) = b
        .emit_prim(
            b1,
            PrimOp::ArraySet,
            &[b1p[2], b1p[0], add_f],
            arr_f.clone(),
            sp(),
        )
        .expect("sf");
    let (_, _tup) = b
        .emit_prim(
            b1,
            PrimOp::TupleMake,
            &[b1p[0], c1],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            sp(),
        )
        .expect("tup");
    let (itb, itp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_i.clone())])
        .expect("itb");
    let (_, icf) = b
        .emit_const(itb, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("icf");
    let (_, iset) = b
        .emit_prim(
            itb,
            PrimOp::ArraySet,
            &[itp[0], c0, c1],
            arr_i.clone(),
            sp(),
        )
        .expect("iset");
    b.set_region_results(itb, &[icf, iset]).expect("ritb");
    let (_, inner_outs) = b
        .emit_theta(b1, itb, &[s_i], std::slice::from_ref(&arr_i), sp())
        .expect("itheta");

    let (_, next_i) = b
        .emit_prim(b1, PrimOp::Add, &[b1p[0], c1], i_small.clone(), sp())
        .expect("ni");
    let (_, c_true) = b
        .emit_const(b1, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct");
    b.set_region_results(b1, &[c_true, next_i, inner_outs[0], s_f])
        .expect("rb1");

    let (_, gouts) = b
        .emit_gamma(
            tb,
            cond,
            &[tp[0], tp[1], tp[2]],
            &[b0, b1],
            &[
                bool_f.clone(),
                i_small.clone(),
                arr_i.clone(),
                arr_f.clone(),
            ],
            sp(),
        )
        .expect("gm");
    b.set_region_results(tb, &gouts).expect("rtb");

    let (_, touts) = b
        .emit_theta(
            rid,
            tb,
            &[c0, a_i0, a_f0],
            &[i_small.clone(), arr_i.clone(), arr_f.clone()],
            sp(),
        )
        .expect("theta");
    let (_, final_v) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[touts[1], c0], int_f.clone(), sp())
        .expect("fv");
    b.set_region_results(rid, &[final_v]).expect("fres");
    let mut zir = b.finish();
    zir.entry = Some(fid);
    assert_eq!(run_jit_entry(&zir), 1);
}

#[test]
fn covers_three_state_machine_theta_dispatch_and_threading() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let st_f = closed_int(0, 2);
    let acc_f = closed_int(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (fid, rid, _) = b
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("main");
    let (_, s0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), st_f.clone(), sp())
        .expect("s0");
    let (_, s1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), st_f.clone(), sp())
        .expect("s1");
    let (_, s2) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), st_f.clone(), sp())
        .expect("s2");
    let (_, a0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), acc_f.clone(), sp())
        .expect("a0");
    let (_, one) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), acc_f.clone(), sp())
        .expect("one");
    let (_, ten) = b
        .emit_const(rid, ConstVal::Int(Int::from(10)), acc_f.clone(), sp())
        .expect("ten");

    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(acc_f.clone()),
                ParamSpec::new(acc_f.clone()),
                ParamSpec::new(acc_f.clone()),
            ],
        )
        .expect("tb");
    let out_facts = [
        bool_f.clone(),
        st_f.clone(),
        acc_f.clone(),
        acc_f.clone(),
        acc_f.clone(),
    ];

    let (r_st0, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .expect("r_st0");
    let (_, c3) = b
        .emit_const(r_st0, ConstVal::Int(Int::from(3)), acc_f.clone(), sp())
        .expect("c3");
    let (_, rem) = b
        .emit_prim(r_st0, PrimOp::Mod, &[tp[1], c3], st_f.clone(), sp())
        .expect("rem");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, t0) = b
        .emit_const(g0, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("t0");
    let (_, a_g0) = b
        .emit_prim(g0, PrimOp::Add, &[tp[1], one], acc_f.clone(), sp())
        .expect("ag0");
    b.set_region_results(g0, &[t0, s1, a_g0, tp[2], tp[3]])
        .expect("rg0");

    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, t1) = b
        .emit_const(g1, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("t1");
    let (_, a_g1) = b
        .emit_prim(g1, PrimOp::Add, &[tp[1], one], acc_f.clone(), sp())
        .expect("ag1");
    b.set_region_results(g1, &[t1, s2, a_g1, tp[2], tp[3]])
        .expect("rg1");

    let (g2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g2");
    let (_, f2) = b
        .emit_const(g2, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("f2");
    let (_, fin) = b
        .emit_prim(g2, PrimOp::Add, &[tp[1], tp[2]], acc_f.clone(), sp())
        .expect("fin");
    b.set_region_results(g2, &[f2, s0, tp[1], tp[2], fin])
        .expect("rg2");

    let (_, st0_outs) = b
        .emit_gamma(r_st0, rem, &[], &[g0, g1, g2], &out_facts, sp())
        .expect("st0_gm");
    b.set_region_results(r_st0, &st0_outs).expect("rr_st0");

    let (r_st1, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .expect("r_st1");
    let (_, c_true) = b
        .emit_const(r_st1, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct1");
    let (k0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("k0");
    b.set_region_results(k0, &[c_true, s0, tp[1], tp[2], tp[3]])
        .expect("rk0");
    let (k1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("k1");
    let (_, a_k1) = b
        .emit_prim(k1, PrimOp::Add, &[tp[1], one], acc_f.clone(), sp())
        .expect("ak1");
    b.set_region_results(k1, &[c_true, s2, a_k1, tp[2], tp[3]])
        .expect("rk1");
    let (_, st1_outs) = b
        .emit_gamma(r_st1, c_true, &[], &[k0, k1], &out_facts, sp())
        .expect("st1_gm");
    b.set_region_results(r_st1, &st1_outs).expect("rr_st1");

    let (r_st2, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .expect("r_st2");
    let (_, t2) = b
        .emit_const(r_st2, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("t2");
    b.set_region_results(r_st2, &[t2, s0, tp[1], tp[2], tp[3]])
        .expect("rr_st2");

    let (_, disp_outs) = b
        .emit_gamma(tb, tp[0], &[], &[r_st0, r_st1, r_st2], &out_facts, sp())
        .expect("disp");
    b.set_region_results(tb, &disp_outs).expect("rtb");

    let (_, touts) = b
        .emit_theta(
            rid,
            tb,
            &[s0, a0, ten, a0],
            &[st_f.clone(), acc_f.clone(), acc_f.clone(), acc_f.clone()],
            sp(),
        )
        .expect("theta");
    b.set_region_results(rid, &[touts[3]]).expect("fres");
    let mut zir = b.finish();
    zir.entry = Some(fid);

    assert!(const_bool(&zir, ValueId(9999)).is_none());
    assert!(const_bool(&zir, s0).is_none());
    assert!(const_int(&zir, ValueId(9999)).is_none());
    assert_eq!(const_int(&zir, s2), Some(2));
    assert!(const_int(&zir, tp[0]).is_none());

    assert_eq!(run_jit_entry(&zir), 12);
}
