//! Targeted Wave O21 coverage tests (Part C): closes final >= 95.0% R/F/L gaps across
//! `ssa_prim_small_int.rs`, `ssa_gamma_fuse.rs`, `ssa_flat_mut_licm.rs`,
//! `ssa_theta_dispatch.rs`, `ssa_theta_thread.rs`, `ssa_slp.rs`, and `ssa_flat_header_licm.rs`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Value as ClifValue;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParBoolOp,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

use crate::OptLevel;
use crate::jit::{JitConfig, JitModule};
use crate::ssa_flat_mut_licm::{HoistedMutFlat, HoistedMutFlatTable, region_has_array_set};
use crate::ssa_slp::collect_cryptosafe_regions;
use crate::ssa_theta_dispatch::{collect_used_node_inputs, is_exit_only_slot};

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
fn covers_boxed_small_int_ops_and_gamma_fuse_rejections() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let dyn_f = EdgeFact::typed(ZirType::Unknown);
    let i_small = closed_int(0, 3);

    // Helper taking TWO boxed Int params (no interval -> stays ValRepr::Boxed!).
    let (helper_fid, hrid, hps) = b
        .begin_function(
            it.intern("boxed_ops"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp(),
        )
        .expect("helper");
    let (_, v_sub) = b
        .emit_prim(hrid, PrimOp::Sub, &[hps[0], hps[1]], int_f.clone(), sp())
        .expect("sub");
    let (_, v_mul) = b
        .emit_prim(hrid, PrimOp::Mul, &[v_sub, hps[1]], int_f.clone(), sp())
        .expect("mul");
    let (_, v_eq_ub) = b
        .emit_prim(hrid, PrimOp::Eq, &[v_mul, hps[0]], bool_f.clone(), sp())
        .expect("eq");
    let (_, _v_lt_box) = b
        .emit_prim(hrid, PrimOp::Lt, &[hps[0], hps[1]], dyn_f.clone(), sp())
        .expect("lt_box");
    // Gamma-fuse rejection cases:
    // 1) 3-branch Gamma followed by 2-branch Gamma (hits `let [br_f, br_t] = *brs else`).
    let (_, sel_i) = b
        .emit_const(hrid, ConstVal::Int(Int::from(1)), i_small.clone(), sp())
        .expect("sel_i");
    let (t0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("t0");
    let (t1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("t1");
    let (t2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("t2");
    b.set_region_results(t0, &[v_mul]).expect("rt0");
    b.set_region_results(t1, &[v_mul]).expect("rt1");
    b.set_region_results(t2, &[v_mul]).expect("rt2");
    let (_, _g3) = b
        .emit_gamma(
            hrid,
            sel_i,
            &[],
            &[t0, t1, t2],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("g3");
    // 2) Two adjacent binary Gammas with SAME UnboxedI64 selector (hits `SsaVal::Bool else`).
    let (u0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("u0");
    let (u1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("u1");
    b.set_region_results(u0, &[v_mul]).expect("ru0");
    b.set_region_results(u1, &[v_sub]).expect("ru1");
    let (_, _gi1) = b
        .emit_gamma(
            hrid,
            sel_i,
            &[],
            &[u0, u1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gi1");
    let (v0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("v0");
    let (v1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("v1");
    b.set_region_results(v0, &[v_mul]).expect("rv0");
    b.set_region_results(v1, &[v_sub]).expect("rv1");
    let (_, _gi2) = b
        .emit_gamma(
            hrid,
            sel_i,
            &[],
            &[v0, v1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gi2");
    // 3) 0-output Gamma (hits `outs.is_empty()`).
    let (z0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("z0");
    let (z1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("z1");
    let (_, _) = b
        .emit_gamma(hrid, v_eq_ub, &[], &[z0, z1], &[], sp())
        .expect("g0out");
    b.set_region_results(hrid, &[v_mul]).expect("hres");

    let (main_fid, mrid, _) = b
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("main");
    let (_, c10) = b
        .emit_const(mrid, ConstVal::Int(Int::from(10)), int_f.clone(), sp())
        .expect("c10");
    let (_, c3) = b
        .emit_const(mrid, ConstVal::Int(Int::from(3)), int_f.clone(), sp())
        .expect("c3");
    let (_, call_o) = b
        .emit_apply(
            mrid,
            ApplyTarget::Direct(helper_fid),
            &[c10, c3],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("call");
    b.set_region_results(mrid, &[call_o[0]]).expect("mres");
    let mut zir = b.finish();
    zir.entry = Some(main_fid);
    assert_eq!(run_jit_entry(&zir), 21);
}

#[test]
fn covers_mut_licm_helpers_cryptosafe_and_dispatch_analysis() {
    // 1. HoistedMutFlatTable::restore with Some(prev).
    let mut hm = HoistedMutFlatTable::default();
    let h1 = HoistedMutFlat {
        pre_ptr: ClifValue::from_u32(1),
        len: ClifValue::from_u32(2),
        obj_tag: ClifValue::from_u32(3),
    };
    let h2 = HoistedMutFlat {
        pre_ptr: ClifValue::from_u32(4),
        len: ClifValue::from_u32(5),
        obj_tag: ClifValue::from_u32(6),
    };
    assert!(hm.insert(ValueId(1), h1).is_none());
    let prev = hm.insert(ValueId(1), h2);
    assert!(prev.is_some());
    hm.restore(vec![(ValueId(1), prev)]);
    assert_eq!(hm.get(ValueId(1)).expect("h1").pre_ptr, h1.pre_ptr);

    // 2. Build module with Gamma, ElseHandle (with default_arm), Theta, Lambda, ParBool, ArraySet
    //    to cover region_has_array_set, collect_used_node_inputs, is_exit_only_slot, and
    //    collect_cryptosafe_regions.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, rid, ps) = b
        .begin_function(
            it.intern("scan_fn"),
            &[
                ParamSpec::new(arr_i.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    // Gamma containing ElseHandle (with default arm) + Theta + Lambda + ParBool.
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, cv0) = b
        .emit_const(eb, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("cv0");
    b.set_region_results(eb, &[cv0]).expect("reb");
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh");
    b.set_region_results(eh, &[ps[1]]).expect("reh");
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    b.set_region_results(ed, &[ps[1]]).expect("red");
    let (_, _) = b
        .emit_else_handle(
            gb,
            eb,
            &[ElseArm {
                atom: it.intern("e"),
                handler: eh,
            }],
            Some(ed),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh_n");
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("tb");
    let (_, cf) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    b.set_region_results(tb, &[cf, tp[0]]).expect("rtb");
    let (_, _) = b
        .emit_theta(gb, tb, &[ps[1]], std::slice::from_ref(&int_f), sp())
        .expect("th");
    let (lb, lp) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
        .expect("lb");
    b.set_region_results(lb, &[lp[0]]).expect("rlb");
    let (_, _) = b
        .emit_lambda(gb, lb, 1, 0, &[], EdgeFact::typed(ZirType::Unknown), sp())
        .expect("lam");
    let (pb0, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb0");
    b.set_region_results(pb0, &[ps[2]]).expect("rpb0");
    let (pb1, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb1");
    b.set_region_results(pb1, &[ps[2]]).expect("rpb1");
    let (_, _) = b
        .emit_par_bool(
            gb,
            ParBoolOp::And,
            true,
            &[],
            &[pb0, pb1],
            bool_f.clone(),
            sp(),
        )
        .expect("pb");
    b.set_region_results(gb, &[ps[1]]).expect("rgb");
    let (_, gouts) = b
        .emit_gamma(rid, ps[2], &[], &[gb], std::slice::from_ref(&int_f), sp())
        .expect("gm");
    let (set_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("sr");
    let (_, aset) = b
        .emit_prim(
            set_r,
            PrimOp::ArraySet,
            &[ps[0], ps[1], ps[1]],
            arr_i.clone(),
            sp(),
        )
        .expect("aset");
    b.set_region_results(set_r, &[aset]).expect("rsr");
    b.set_region_results(rid, &[gouts[0]]).expect("fres");
    let mut m = b.finish();
    m.cryptosafe_funcs.push(fid);

    assert!(!region_has_array_set(&m, RegionId(999)));
    assert!(!region_has_array_set(&m, rid));
    assert!(region_has_array_set(&m, set_r));
    let used = collect_used_node_inputs(&m, rid);
    assert!(used.contains(&ps[2]));
    let cs = collect_cryptosafe_regions(&m);
    assert!(cs.contains(&gb) && cs.contains(&tb));
    // is_exit_only_slot false paths.
    assert!(!is_exit_only_slot(&m, ps[0], ValueId(9999), ps[2]));
    assert!(!is_exit_only_slot(&m, ps[0], ps[1], ps[2]));
    assert!(!is_exit_only_slot(&m, ps[0], gouts[0], ValueId(9999)));
    assert!(!is_exit_only_slot(&m, ps[0], gouts[0], ps[2]));
    assert!(!is_exit_only_slot(&m, ps[0], cv0, cv0));
}

#[test]
fn covers_dynamic_three_state_sm_and_flat_i64_mut_licm_guard() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let st_f = closed_int(0, 2);
    let acc_f = closed_int(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    // Function taking dynamic initial state `s_in: 0..2` -> exercises emit_sm_switch (3-way),
    // 2-way Gamma with I64 selector inside a state, and non-tail Gamma fallback inside a state.
    let (sm_fid, sm_r, sm_p) = b
        .begin_function(
            it.intern("dyn_sm"),
            &[ParamSpec::new(st_f.clone())],
            false,
            sp(),
        )
        .expect("dyn_sm");
    let (_, zero) = b
        .emit_const(sm_r, ConstVal::Int(Int::from(0)), acc_f.clone(), sp())
        .expect("z");
    let (_, one) = b
        .emit_const(sm_r, ConstVal::Int(Int::from(1)), acc_f.clone(), sp())
        .expect("o");
    let (_, two) = b
        .emit_const(sm_r, ConstVal::Int(Int::from(2)), st_f.clone(), sp())
        .expect("tw");
    let (_, s0_c) = b
        .emit_const(sm_r, ConstVal::Int(Int::from(0)), st_f.clone(), sp())
        .expect("s0c");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(st_f.clone()), ParamSpec::new(acc_f.clone())],
        )
        .expect("tb");
    let out_f = [bool_f.clone(), st_f.clone(), acc_f.clone()];

    // State 0: 2-way Gamma with UnboxedI64 selector (hits ssa_theta_thread lines 186-194)
    //          jumping to dynamic next state `next_s`.
    let (st0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("st0");
    let (_, sel01) = b
        .emit_prim(st0, PrimOp::Mod, &[tp[1], two], closed_int(0, 1), sp())
        .expect("sel01");
    let (b0a, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b0a");
    let (_, ct0) = b
        .emit_const(b0a, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct0");
    let (_, a1) = b
        .emit_prim(b0a, PrimOp::Add, &[tp[1], one], acc_f.clone(), sp())
        .expect("a1");
    let (_, dyn_s) = b
        .emit_prim(b0a, PrimOp::Add, &[tp[0], one], st_f.clone(), sp())
        .expect("ds");
    b.set_region_results(b0a, &[ct0, dyn_s, a1]).expect("rb0a");
    let (b0b, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b0b");
    let (_, cf0) = b
        .emit_const(b0b, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf0");
    b.set_region_results(b0b, &[cf0, s0_c, tp[1]])
        .expect("rb0b");
    let (_, st0_o) = b
        .emit_gamma(st0, sel01, &[], &[b0a, b0b], &out_f, sp())
        .expect("st0g");
    b.set_region_results(st0, &st0_o).expect("rst0");

    // State 1: non-tail Gamma (followed by Add) -> hits lower_sm_region fallback (lines 288-290).
    let (st1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("st1");
    let (_, lt1) = b
        .emit_prim(st1, PrimOp::Lt, &[tp[1], two], bool_f.clone(), sp())
        .expect("lt1");
    let (n0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("n0");
    b.set_region_results(n0, &[zero]).expect("rn0");
    let (n1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("n1");
    b.set_region_results(n1, &[one]).expect("rn1");
    let (_, ngo) = b
        .emit_gamma(st1, lt1, &[], &[n0, n1], std::slice::from_ref(&acc_f), sp())
        .expect("ngm");
    let (_, a2) = b
        .emit_prim(st1, PrimOp::Add, &[tp[1], ngo[0]], acc_f.clone(), sp())
        .expect("a2");
    let (_, ct1) = b
        .emit_const(st1, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct1");
    b.set_region_results(st1, &[ct1, two, a2]).expect("rst1");

    // State 2: exits cleanly.
    let (st2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("st2");
    let (_, cf2) = b
        .emit_const(st2, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf2");
    b.set_region_results(st2, &[cf2, s0_c, tp[1]])
        .expect("rst2");

    let (_, disp) = b
        .emit_gamma(tb, tp[0], &[], &[st0, st1, st2], &out_f, sp())
        .expect("disp");
    b.set_region_results(tb, &disp).expect("rtb");
    let (_, touts) = b
        .emit_theta(
            sm_r,
            tb,
            &[sm_p[0], zero],
            &[st_f.clone(), acc_f.clone()],
            sp(),
        )
        .expect("th");
    b.set_region_results(sm_r, &[touts[1]]).expect("rsm");

    // Clean flat-i64 mut LICM loop in main (no inner Theta -> hits ObjTag::FlatI64 in guard_mut_flat_set).
    let (main_fid, mrid, _) = b
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("main");
    let (_, m0) = b
        .emit_const(mrid, ConstVal::Int(Int::from(0)), closed_int(0, 4), sp())
        .expect("m0");
    let (_, m1) = b
        .emit_const(mrid, ConstVal::Int(Int::from(1)), closed_int(0, 4), sp())
        .expect("m1");
    let (_, m3) = b
        .emit_const(mrid, ConstVal::Int(Int::from(3)), closed_int(0, 4), sp())
        .expect("m3");
    let (_, ma0) = b
        .emit_prim(
            mrid,
            PrimOp::ArrayMake,
            &[m0, m0, m0, m0],
            arr_i.clone(),
            sp(),
        )
        .expect("ma0");
    let (mtb, mtp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(closed_int(0, 4)),
                ParamSpec::new(arr_i.clone()),
            ],
        )
        .expect("mtb");
    let (_, mg) = b
        .emit_prim(
            mtb,
            PrimOp::ArrayGet,
            &[mtp[1], mtp[0]],
            closed_int(0, 10),
            sp(),
        )
        .expect("mg");
    let (_, mval) = b
        .emit_prim(mtb, PrimOp::Add, &[mg, m1], closed_int(0, 10), sp())
        .expect("mval");
    let (_, ms) = b
        .emit_prim(
            mtb,
            PrimOp::ArraySet,
            &[mtp[1], mtp[0], mval],
            arr_i.clone(),
            sp(),
        )
        .expect("ms");
    let (_, mi1) = b
        .emit_prim(mtb, PrimOp::Add, &[mtp[0], m1], closed_int(0, 4), sp())
        .expect("mi1");
    let (_, mcond) = b
        .emit_prim(mtb, PrimOp::Lt, &[mi1, m3], bool_f.clone(), sp())
        .expect("mc");
    b.set_region_results(mtb, &[mcond, mi1, ms]).expect("rmtb");
    let (_, mtouts) = b
        .emit_theta(
            mrid,
            mtb,
            &[m0, ma0],
            &[closed_int(0, 4), arr_i.clone()],
            sp(),
        )
        .expect("mth");
    let (_, mv0) = b
        .emit_prim(
            mrid,
            PrimOp::ArrayGet,
            &[mtouts[1], m0],
            closed_int(0, 10),
            sp(),
        )
        .expect("mv0");
    let (_, sm_s0) = b
        .emit_const(mrid, ConstVal::Int(Int::from(0)), st_f.clone(), sp())
        .expect("sms0");
    let (_, sm_out) = b
        .emit_apply(
            mrid,
            ApplyTarget::Direct(sm_fid),
            &[sm_s0],
            std::slice::from_ref(&acc_f),
            sp(),
        )
        .expect("smcall");
    let (_, tot) = b
        .emit_prim(mrid, PrimOp::Add, &[mv0, sm_out[0]], acc_f.clone(), sp())
        .expect("tot");
    b.set_region_results(mrid, &[tot]).expect("mres");
    let mut zir = b.finish();
    zir.entry = Some(main_fid);
    assert_eq!(run_jit_entry(&zir), 3);
}
