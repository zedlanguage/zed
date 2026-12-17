//! Unit tests for `SpecFanoutGate` and direct-call fan-out profitability.

#![forbid(unsafe_code)]

use super::*;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

#[test]
fn profitability_and_always_allowed_cover_all_predicates() {
    let base = BodyMetrics {
        nodes: 20,
        gammas: 2,
        thetas: 1,
        else_handles: 1,
        applies: 1,
        allocs: 1,
    };
    let d = BodyMetrics::default();
    assert!(base.is_large_callee());
    assert!(!BodyMetrics { nodes: 11, ..d }.is_large_callee());
    assert!(
        BodyMetrics {
            nodes: 4,
            thetas: 1,
            ..d
        }
        .is_large_callee()
    );
    assert!(is_profitable_spec(base, base, true) && !is_profitable_spec(base, base, false));
    assert!(is_profitable_spec(
        base,
        BodyMetrics { nodes: 15, ..base },
        false
    ));
    assert!(!is_profitable_spec(
        base,
        BodyMetrics { nodes: 16, ..base },
        false
    ));
    let no_loop = BodyMetrics { thetas: 0, ..base };
    assert!(!is_profitable_spec(
        base,
        BodyMetrics { gammas: 1, ..base },
        false
    ));
    assert!(is_profitable_spec(
        no_loop,
        BodyMetrics {
            gammas: 1,
            ..no_loop
        },
        false
    ));
    assert!(!is_profitable_spec(
        base,
        BodyMetrics {
            nodes: 90,
            thetas: 0,
            ..base
        },
        false
    ));
    assert!(is_profitable_spec(
        base,
        BodyMetrics { thetas: 0, ..base },
        false
    ));
    let no_eh = BodyMetrics {
        else_handles: 0,
        ..base
    };
    assert!(is_profitable_spec(base, no_eh, false));
    assert!(is_profitable_spec(
        base,
        BodyMetrics { applies: 0, ..base },
        false
    ));
    assert!(is_profitable_spec(
        base,
        BodyMetrics { allocs: 0, ..base },
        false
    ));

    let mut seeds = BtaSeeds::default();
    let c_int = [SpecArg::Const(ConstVal::Int(Int::from(7)))];
    let small = BodyMetrics { nodes: 5, ..d };
    let f0 = FuncId(0);
    assert!(!is_always_allowed_spec(f0, base, &c_int, &seeds, false));
    assert!(is_always_allowed_spec(f0, base, &c_int, &seeds, true));
    assert!(is_always_allowed_spec(f0, small, &c_int, &seeds, false));
    assert!(is_always_allowed_spec(
        f0,
        base,
        &[SpecArg::Closure(DefId(1))],
        &seeds,
        false
    ));
    assert!(is_always_allowed_spec(
        f0,
        base,
        &[SpecArg::Refined(Digest::ZERO)],
        &seeds,
        false
    ));
    seeds
        .static_params
        .insert((f0, 0), crate::bta::StageLevel::COMPILE_TIME);
    assert!(is_always_allowed_spec(f0, base, &c_int, &seeds, false));
}

#[test]
fn gate_caps_low_yield_after_two_and_measures_nested_regions() {
    let mut interner = Interner::new();
    let (sp, int_f, bool_f) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut mb = ModuleBuilder::new();
    let (fid, rid, pv) = mb
        .begin_function(
            interner.intern("w"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("fn");
    let (_, b0) = mb
        .emit_const(rid, ConstVal::Bool(true), bool_f, sp)
        .expect("b");
    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, arr) = mb
        .emit_prim(g0, PrimOp::ArrayMake, &[pv[0]], int_f.clone(), sp)
        .expect("a");
    mb.set_region_results(g0, &[arr]).expect("gr0");
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    mb.set_region_results(g1, &[pv[0]]).expect("gr1");
    let (_, g_out) = mb
        .emit_gamma(rid, b0, &[], &[g0, g1], std::slice::from_ref(&int_f), sp)
        .expect("g");
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    mb.set_region_results(eb, &[g_out[0]]).expect("er");
    let (ed, _) = mb.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    mb.set_region_results(ed, &[pv[0]]).expect("edr");
    let (_, eo) = mb
        .emit_else_handle(
            rid,
            eb,
            &[],
            Some(ed),
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("e");
    let (lb, _) = mb.create_region(RegionKind::Lambda, &[]).expect("lb");
    mb.set_region_results(lb, &[pv[0]]).expect("lr");
    let _ = mb
        .emit_lambda(rid, lb, 0, 1, &[], int_f.clone(), sp)
        .expect("l");
    let (_, ao) = mb
        .emit_apply(
            rid,
            zed_zir::ApplyTarget::Direct(fid),
            &[eo[0]],
            &[int_f],
            sp,
        )
        .expect("app");
    mb.set_region_results(rid, &ao).expect("res");
    let m = mb.finish();

    let mut gate = SpecFanoutGate::new(1);
    let met = gate.source_metrics(&m, fid);
    assert!(met.gammas >= 1 && met.else_handles >= 1 && met.applies >= 1 && met.allocs >= 1);
    assert_eq!(gate.source_metrics(&m, fid), met);
    let mask = static_param_mask(&[SpecArg::Const(ConstVal::Int(Int::from(1)))]);
    assert!(!gate.should_skip_prespawn(fid, mask, false));
    assert!(gate.decide_post_fold(&m, &m, fid, rid, (mask, false), false));
    assert!(gate.decide_post_fold(&m, &m, fid, rid, (mask, false), false));
    assert!(gate.should_skip_prespawn(fid, mask, false));
    assert!(!gate.should_skip_prespawn(fid, mask, true));
    assert!(!gate.decide_post_fold(&m, &m, fid, rid, (mask, false), false));
    assert!(gate.decide_post_fold(&m, &m, fid, rid, (mask, true), false));
    assert!(gate.decide_post_fold(&m, &m, fid, rid, (mask, false), true));
    // Exercise both decide_post_fold rejection and prespawn skip inside spec_call.rs.
    let mut mb2 = ModuleBuilder::new();
    let int2 = EdgeFact::typed(ZirType::Int);
    let ps = ParamSpec::new(int2.clone());
    let (wf, wr, wp) = mb2
        .begin_function(interner.intern("big"), &[ps.clone(), ps.clone()], false, sp)
        .expect("w");
    let mut acc = wp[1];
    for _ in 0..12 {
        acc = mb2
            .emit_prim(wr, PrimOp::Add, &[acc, wp[0]], int2.clone(), sp)
            .expect("a")
            .1;
    }
    mb2.set_region_results(wr, &[acc]).expect("wr");
    let (mf, mr, mp) = mb2
        .begin_function(interner.intern("ent"), &[ps], true, sp)
        .expect("m");
    mb2.set_entry(mf);
    let mut tot = mp[0];
    for k in 1..=4 {
        let c = mb2
            .emit_const(mr, ConstVal::Int(Int::from(k)), int2.clone(), sp)
            .expect("c")
            .1;
        let o = mb2
            .emit_apply(
                mr,
                zed_zir::ApplyTarget::Direct(wf),
                &[c, mp[0]],
                std::slice::from_ref(&int2),
                sp,
            )
            .expect("ap")
            .1[0];
        tot = mb2
            .emit_prim(mr, PrimOp::Add, &[tot, o], int2.clone(), sp)
            .expect("t")
            .1;
    }
    let c5 = mb2
        .emit_const(mr, ConstVal::Int(Int::from(5)), int2.clone(), sp)
        .expect("c5")
        .1;
    let o5 = mb2
        .emit_apply(
            mr,
            zed_zir::ApplyTarget::Direct(wf),
            &[mp[0], c5],
            std::slice::from_ref(&int2),
            sp,
        )
        .expect("ap5")
        .1[0];
    tot = mb2
        .emit_prim(mr, PrimOp::Add, &[tot, o5], int2.clone(), sp)
        .expect("t5")
        .1;
    mb2.set_region_results(mr, &[tot]).expect("mr2");
    let m2 = mb2.finish();
    let mut cache = crate::memo::MixResidualCache::default();
    let out = crate::mix::mix_module(
        &m2,
        &BtaSeeds::default(),
        &mut interner,
        crate::mix::MixConfig::default(),
        &mut cache,
    )
    .expect("mix");
    assert!(out.stats.specialized_funcs <= MAX_LOW_YIELD_CLONES);

    // Cover profitable decide_post_fold (shrunk body) and >4x bloat immediate rejection.
    let mut mb_small = ModuleBuilder::new();
    let (sf, sr, spv) = mb_small
        .begin_function(
            interner.intern("s"),
            &[ParamSpec::new(int2.clone())],
            true,
            sp,
        )
        .expect("sf");
    mb_small.set_region_results(sr, &[spv[0]]).expect("sr");
    let m_small = mb_small.finish();
    let mut g2 = SpecFanoutGate::new(2);
    assert!(g2.decide_post_fold(&m2, &m_small, wf, sr, (1, false), false));
    // >4x bloat: src has 1 node (sf), dst has 12 nodes (wr) -> immediate reject!
    let mut g3 = SpecFanoutGate::new(2);
    assert!(!g3.decide_post_fold(&m_small, &m2, sf, wr, (2, false), false));

    // Cover Theta + ElseArm in measure_body.
    let mut mb_th = ModuleBuilder::new();
    let (tf, tr, tp) = mb_th
        .begin_function(
            interner.intern("th"),
            &[ParamSpec::new(int2.clone())],
            true,
            sp,
        )
        .expect("tf");
    let (tb, tbp) = mb_th
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int2.clone())])
        .expect("tb");
    let bc = mb_th
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("bc")
        .1;
    mb_th.set_region_results(tb, &[bc, tbp[0]]).expect("tbr");
    let to = mb_th
        .emit_node(
            tr,
            NodeKind::Theta { body: tb },
            &[tp[0]],
            std::slice::from_ref(&int2),
            sp,
        )
        .expect("thn")
        .1;
    let (eb2, _) = mb_th.create_region(RegionKind::ElseBody, &[]).expect("eb2");
    mb_th.set_region_results(eb2, &[to[0]]).expect("eb2r");
    let (ah, _) = mb_th
        .create_region(RegionKind::ElseHandler, &[])
        .expect("ah");
    mb_th.set_region_results(ah, &[tp[0]]).expect("ahr");
    let atom = interner.intern("err");
    let (_, eo2) = mb_th
        .emit_else_handle(
            tr,
            eb2,
            &[zed_zir::ElseArm { atom, handler: ah }],
            None,
            &[],
            &[int2],
            sp,
        )
        .expect("eh2");
    mb_th.set_region_results(tr, &eo2).expect("trr");
    let m_th = mb_th.finish();
    let tm = measure_body(&m_th, m_th.funcs.get(tf).expect("tf").body);
    assert!(tm.thetas == 1 && tm.else_handles == 1);
}
