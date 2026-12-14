//! Targeted Wave O21 coverage tests (Part D): covers 4-arm `ElseHandle` switch,
//! trivial `F32`/`Atom` branch select in `ssa_flat_else.rs`, `ssa_ctrl.rs`
//! static-branch `TailJumped`, indirect `Apply` (`ssa_lower.rs`), `ssa_slp.rs`
//! cryptosafe traversal guards, `ssa_flat_mut_licm.rs` mutated-ZIR guards, and
//! `ssa_theta_dispatch.rs` guard/rejection paths.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IdSpan, IntInterval,
    ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ZirModule, ZirType,
};

use crate::jit::{JitConfig, JitModule};
use crate::ssa_slp::collect_cryptosafe_regions;
use crate::ssa_theta_dispatch::{const_int, is_exit_only_slot};

fn sp() -> Span {
    Span::synthetic()
}

fn run_jit_entry(zir: &ZirModule) -> i64 {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let jit = JitModule::compile(zir, &rc, JitConfig::default()).expect("jit");
    let mut ctx = RtContext::default();
    let w = jit.call_entry_owned(&mut ctx).expect("run");
    w.as_int().expect("small int")
}

fn build_four_arm_else_and_static_tail_mod() -> ZirModule {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let i_small = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let err_f = EdgeFact::unknown();

    let (tfid, tr, tps) = b
        .begin_function(
            it.intern("tail_static"),
            &[ParamSpec::new(i_small.clone())],
            true,
            sp(),
        )
        .expect("tf");
    let (_, c0) = b
        .emit_const(tr, ConstVal::Int(Int::from(0)), i_small.clone(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(tr, ConstVal::Int(Int::from(1)), i_small.clone(), sp())
        .expect("c1");
    let (_, ct) = b
        .emit_const(tr, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct");
    let (_, is_z) = b
        .emit_prim(tr, PrimOp::Eq, &[tps[0], c0], bool_f.clone(), sp())
        .expect("eqz");
    let (gb_t, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gbt");
    b.set_region_results(gb_t, &[c0]).expect("rgbt");
    let (gb_f, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gbf");
    let (_, sub) = b
        .emit_prim(gb_f, PrimOp::Sub, &[tps[0], c1], i_small.clone(), sp())
        .expect("sub");
    let (sb_f, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("sbf");
    b.set_region_results(sb_f, &[c1]).expect("rsbf");
    let (sb_t, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("sbt");
    let (_, rec) = b
        .emit_apply(
            sb_t,
            ApplyTarget::Direct(tfid),
            &[sub],
            std::slice::from_ref(&i_small),
            sp(),
        )
        .expect("rec");
    b.set_region_results(sb_t, &[rec[0]]).expect("rsbt");
    let (_, sg) = b
        .emit_gamma(
            gb_f,
            ct,
            &[],
            &[sb_f, sb_t],
            std::slice::from_ref(&i_small),
            sp(),
        )
        .expect("sg");
    b.set_region_results(gb_f, &[sg[0]]).expect("rgbf");
    let (_, og) = b
        .emit_gamma(
            tr,
            is_z,
            &[],
            &[gb_f, gb_t],
            std::slice::from_ref(&i_small),
            sp(),
        )
        .expect("og");
    b.set_region_results(tr, &[og[0]]).expect("rtr");

    let (mid, mr, _) = b
        .begin_function(it.intern("main"), &[], true, sp())
        .expect("m");
    let (_, m3) = b
        .emit_const(mr, ConstVal::Int(Int::from(3)), i_small.clone(), sp())
        .expect("m3");
    let (_, tres) = b
        .emit_apply(
            mr,
            ApplyTarget::Direct(tfid),
            &[m3],
            std::slice::from_ref(&i_small),
            sp(),
        )
        .expect("tc");
    let (lbody, lps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(i_small.clone())])
        .expect("lb");
    b.set_region_results(lbody, &[lps[0]]).expect("rlb");
    let (_, lam) = b
        .emit_lambda(mr, lbody, 1, 1, &[], EdgeFact::unknown(), sp())
        .expect("lam");
    let (_, ind) = b
        .emit_apply(
            mr,
            ApplyTarget::Indirect,
            &[lam, tres[0]],
            std::slice::from_ref(&i_small),
            sp(),
        )
        .expect("ind");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, m1) = b
        .emit_const(eb, ConstVal::Int(Int::from(1)), i_small.clone(), sp())
        .expect("m1");
    b.set_region_results(eb, &[m1]).expect("reb");
    let mut arms = Vec::new();
    for name in ["e1", "e2", "e3", "e4"] {
        let (eh, _) = b
            .create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_f.clone())])
            .expect("eh");
        b.set_region_results(eh, &[ind[0]]).expect("reh");
        arms.push(ElseArm {
            atom: it.intern(name),
            handler: eh,
        });
    }
    let (_, eout) = b
        .emit_else_handle(mr, eb, &arms, None, &[], &[i_small], sp())
        .expect("eh4");
    b.set_region_results(mr, &[eout[0]]).expect("rmr");
    let mut zir = b.finish();
    zir.entry = Some(mid);
    zir
}

#[test]
fn covers_four_arm_else_switch_indirect_apply_and_static_gamma_tail_jump() {
    let zir = build_four_arm_else_and_static_tail_mod();
    assert_eq!(run_jit_entry(&zir), 1);

    let mut z_cs = zir.clone();
    let valid_fid = FuncId(0);
    z_cs.cryptosafe_funcs.push(valid_fid);
    z_cs.cryptosafe_funcs.push(FuncId(99_999));
    let body0 = z_cs.funcs.get(valid_fid).expect("f0").body;
    z_cs.regions
        .get_mut(body0)
        .expect("r0")
        .nodes
        .push(NodeId(99_999));
    let cs_regs = collect_cryptosafe_regions(&z_cs);
    assert!(cs_regs.contains(&body0));
}

fn build_sel_f32_atom_fn(b: &mut ModuleBuilder, it: &mut Interner) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let (_, r1, p1) = b
        .begin_function(
            it.intern("sel_f32_atom"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(bool_f),
                ParamSpec::new(f32_f.clone()),
                ParamSpec::new(f32_f.clone()),
                ParamSpec::new(atom_f.clone()),
                ParamSpec::new(atom_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("f1");
    let (fa, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("fa");
    b.set_region_results(fa, &[p1[2]]).expect("rfa");
    let (fb, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("fb");
    b.set_region_results(fb, &[p1[3]]).expect("rfb");
    let (_, _gf) = b
        .emit_gamma(r1, p1[0], &[], &[fa, fb], &[f32_f], sp())
        .expect("gf");
    let (aa, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("aa");
    b.set_region_results(aa, &[p1[4]]).expect("raa");
    let (ab, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ab");
    b.set_region_results(ab, &[p1[5]]).expect("rab");
    let (_, ga) = b
        .emit_gamma(r1, p1[1], &[], &[aa, ab], &[atom_f], sp())
        .expect("ga");
    b.set_region_results(r1, &[ga[0]]).expect("r1");
}

fn build_sm_reject_extra_fn(b: &mut ModuleBuilder, it: &mut Interner) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let i_box = EdgeFact::typed(ZirType::Int);
    let (_, r3, p3) = b
        .begin_function(
            it.intern("sm_rejects_extra"),
            &[ParamSpec::new(i_box.clone())],
            true,
            sp(),
        )
        .expect("f3");
    let (_, c0) = b
        .emit_const(r3, ConstVal::Int(Int::from(0)), i_box.clone(), sp())
        .expect("c0");
    let (_, cf) = b
        .emit_const(r3, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    let (tb_ng, tp_ng) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_box.clone()), ParamSpec::new(i_box.clone())],
        )
        .expect("tbng");
    let (_, sum) = b
        .emit_prim(
            tb_ng,
            PrimOp::Add,
            &[tp_ng[0], tp_ng[1]],
            i_box.clone(),
            sp(),
        )
        .expect("add");
    b.set_region_results(tb_ng, &[cf, tp_ng[0], sum])
        .expect("rtbng");
    let (_, t_ng) = b
        .emit_theta(
            r3,
            tb_ng,
            &[c0, p3[0]],
            &[i_box.clone(), i_box.clone()],
            sp(),
        )
        .expect("tng");

    let (tb_bx, tp_bx) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_box.clone()), ParamSpec::new(i_box.clone())],
        )
        .expect("tbbx");
    let (ga, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga");
    b.set_region_results(ga, &[cf, tp_bx[0], tp_bx[1]])
        .expect("rga");
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb");
    b.set_region_results(gb, &[cf, tp_bx[0], tp_bx[1]])
        .expect("rgb");
    let (_, gob) = b
        .emit_gamma(
            tb_bx,
            tp_bx[0],
            &[],
            &[ga, gb],
            &[bool_f, i_box.clone(), i_box.clone()],
            sp(),
        )
        .expect("gob");
    b.set_region_results(tb_bx, &gob).expect("rtbbx");
    let (_, t_bx) = b
        .emit_theta(r3, tb_bx, &[c0, t_ng[1]], &[i_box.clone(), i_box], sp())
        .expect("tbx");
    b.set_region_results(r3, &[t_bx[1]]).expect("rr3");
}

#[test]
fn covers_final_cov95_else_select_and_theta_dispatch_guards() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    build_sel_f32_atom_fn(&mut b, &mut it);
    build_sm_reject_extra_fn(&mut b, &mut it);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let i_small = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let (_, r2, p2) = b
        .begin_function(
            it.intern("sm_rejects"),
            &[ParamSpec::new(i_small.clone())],
            true,
            sp(),
        )
        .expect("f2");
    let (_, c0) = b
        .emit_const(r2, ConstVal::Int(Int::from(0)), i_small.clone(), sp())
        .expect("c0");
    let (_, cf) = b
        .emit_const(r2, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    let (_, cf64) = b
        .emit_const(r2, ConstVal::Unit, unit_f, sp())
        .expect("cf64");
    let (tb1, tp1) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(i_small.clone()),
                ParamSpec::new(i_small.clone()),
            ],
        )
        .expect("tb1");
    let (g1a, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1a");
    b.set_region_results(g1a, &[cf, tp1[0], tp1[1]])
        .expect("rg1a");
    let (gn1, go1) = b
        .emit_gamma(
            tb1,
            tp1[0],
            &[],
            &[g1a],
            &[bool_f.clone(), i_small.clone(), i_small.clone()],
            sp(),
        )
        .expect("go1");
    b.set_region_results(tb1, &go1).expect("rtb1");
    let (_, t1) = b
        .emit_theta(
            r2,
            tb1,
            &[c0, p2[0]],
            &[i_small.clone(), i_small.clone()],
            sp(),
        )
        .expect("t1");
    let (tb2, tp2) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(i_small.clone()),
                ParamSpec::new(i_small.clone()),
            ],
        )
        .expect("tb2");
    let (g2a, gp2a) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_small.clone())])
        .expect("g2a");
    b.set_region_results(g2a, &[cf, tp2[0], gp2a[0]])
        .expect("rg2a");
    let (g2b, gp2b) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_small.clone())])
        .expect("g2b");
    b.set_region_results(g2b, &[cf, tp2[0], gp2b[0]])
        .expect("rg2b");
    let (_, go2) = b
        .emit_gamma(
            tb2,
            tp2[0],
            &[tp2[1]],
            &[g2a, g2b],
            &[bool_f, i_small.clone(), i_small.clone()],
            sp(),
        )
        .expect("go2");
    b.set_region_results(tb2, &go2).expect("rtb2");
    let (_, t2) = b
        .emit_theta(r2, tb2, &[c0, t1[1]], &[i_small.clone(), i_small], sp())
        .expect("t2");
    b.set_region_results(r2, &[t2[1]]).expect("rr2");

    let mut zir = b.finish();
    let rc = zed_zir::plan_module_rc(&zir).expect("rc");
    let _ = JitModule::compile(&zir, &rc, JitConfig::default()).expect("jit");
    assert_eq!(const_int(&zir, cf), Some(0));
    assert_eq!(const_int(&zir, cf64), None);
    assert!(is_exit_only_slot(&zir, tp1[1], go1[2], cf));
    assert!(!is_exit_only_slot(&zir, tp1[1], go1[2], c0));
    assert!(!is_exit_only_slot(&zir, tp1[1], go1[2], go2[0]));
    let mut z_empty_brs = zir.clone();
    z_empty_brs.nodes.get_mut(gn1).expect("gn1").kind = NodeKind::Gamma {
        branches: IdSpan::EMPTY,
    };
    assert!(!is_exit_only_slot(&z_empty_brs, tp1[1], go1[2], go1[0]));
    let mut z_empty_res = zir.clone();
    z_empty_res
        .regions
        .get_mut(g1a)
        .expect("g1a")
        .results
        .clear();
    assert!(!is_exit_only_slot(&z_empty_res, tp1[1], go1[2], go1[0]));
    let mut z_bad_br = zir.clone();
    z_bad_br.region_pool.fill(RegionId(99_999));
    assert!(!is_exit_only_slot(&z_bad_br, tp1[1], go1[2], go1[0]));
    zir.region_pool.clear();
    assert!(!is_exit_only_slot(&zir, tp1[1], go1[2], go1[0]));
}
