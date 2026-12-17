//! Fail-closed guard unit tests for `UMP-8D` stream bridge.

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, ForkMode, JoinMode, ModuleBuilder, NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp,
    RegionKind, ThetaLoopKind, ThetaLoopPlan,
};

use super::tests_builders::{emit_consumer_fold, emit_stage_map, fa_int, fb, fi, sp};
use super::{SkipReason, StreamBridgeConfig, fuse_stream_pipelines};

#[test]
fn fail_closed_guards_escape_cryptosafe_fuel_effect_par_and_budget() {
    let mut interner = Interner::new();
    // 1. Escaping intermediate array.
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(
            interner.intern("esc"),
            &[ParamSpec::new(fa_int())],
            true,
            sp(),
        )
        .unwrap();
    let st = emit_stage_map(&mut mb, body, ps[0], PrimOp::ArrayLen, PrimOp::ArrayGet, 1);
    let fold = emit_consumer_fold(&mut mb, body, st, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb.set_region_results(body, &[fold, st]);
    mb.set_entry(fid);
    let m_esc = mb.finish();
    let out_esc = fuse_stream_pipelines(&m_esc, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out_esc.report.fused_sites.len(), 0);
    assert_eq!(
        out_esc.report.skipped_sites[0].reason,
        SkipReason::EscapingIntermediate
    );

    // 2. Cryptosafe, Fuel/ForWithStops, and BudgetExhausted.
    let mut mb2 = ModuleBuilder::new();
    let (fid2, body2, ps2) = mb2
        .begin_function(
            interner.intern("cs"),
            &[ParamSpec::new(fa_int())],
            true,
            sp(),
        )
        .unwrap();
    let st2 = emit_stage_map(
        &mut mb2,
        body2,
        ps2[0],
        PrimOp::ArrayLen,
        PrimOp::ArrayGet,
        1,
    );
    let fold2 = emit_consumer_fold(&mut mb2, body2, st2, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb2.set_region_results(body2, &[fold2]);
    mb2.set_entry(fid2);
    let mut m_cs = mb2.finish();
    m_cs.cryptosafe_funcs.push(fid2);
    let out_cs = fuse_stream_pipelines(&m_cs, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(
        out_cs.report.skipped_sites[0].reason,
        SkipReason::CryptosafeRegion
    );

    m_cs.cryptosafe_funcs.clear();
    m_cs.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::ForWithStops,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        zed_zir::ThetaStepCountSpec::ExactConst(10),
        None,
        zed_zir::ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: Vec::new(),
            cryptosafe_padded_bound: None,
        },
        false,
        None,
        sp(),
        &interner,
    ));
    let out_fuel = fuse_stream_pipelines(&m_cs, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(
        out_fuel.report.skipped_sites[0].reason,
        SkipReason::FuelBoundedLoop
    );

    m_cs.theta_plans.clear();
    let zero_budget = StreamBridgeConfig {
        max_pipelines: 0,
        ..Default::default()
    };
    let out_b = fuse_stream_pipelines(&m_cs, &zero_budget).unwrap();
    assert_eq!(
        out_b.report.skipped_sites[0].reason,
        SkipReason::BudgetExhausted
    );

    // 3. Effectful PortCall and ParBool boundary inside consumer.
    let mut mb3 = ModuleBuilder::new();
    let io_sym = interner.intern("io");
    let st_f = zed_zir::EdgeFact::typed(zed_zir::ZirType::State(io_sym));
    let (fid3, body3, ps3) = mb3
        .begin_function(
            interner.intern("eff"),
            &[ParamSpec::new(fa_int()), ParamSpec::new(st_f.clone())],
            true,
            sp(),
        )
        .unwrap();
    let st3 = emit_stage_map(
        &mut mb3,
        body3,
        ps3[0],
        PrimOp::ArrayLen,
        PrimOp::ArrayGet,
        1,
    );
    let (_, c0) = mb3
        .emit_const(body3, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, c1) = mb3
        .emit_const(body3, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap();
    let (_, len) = mb3
        .emit_prim(body3, PrimOp::ArrayLen, &[st3], fi(), sp())
        .unwrap();

    let (tb, tps) = mb3
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi()),
                ParamSpec::new(fi()),
                ParamSpec::new(st_f.clone()),
            ],
        )
        .unwrap();
    let (_, el) = mb3
        .emit_prim(tb, PrimOp::ArrayGet, &[st3, tps[0]], fi(), sp())
        .unwrap();
    let (_, p_outs) = mb3
        .emit_port_call(
            tb,
            io_sym,
            PortOp::Push,
            &[tps[2], el],
            std::slice::from_ref(&st_f),
            sp(),
        )
        .unwrap();
    let (_, s3) = mb3
        .emit_prim(tb, PrimOp::Add, &[tps[1], el], fi(), sp())
        .unwrap();
    let (_, ni) = mb3
        .emit_prim(tb, PrimOp::Add, &[tps[0], c1], fi(), sp())
        .unwrap();
    let (_, ct) = mb3
        .emit_prim(tb, PrimOp::Lt, &[ni, len], fb(), sp())
        .unwrap();
    let _ = mb3.set_region_results(tb, &[ct, ni, s3, p_outs[0]]);
    let (_, to) = mb3
        .emit_theta(body3, tb, &[c0, c0, ps3[1]], &[fi(), fi(), st_f], sp())
        .unwrap();
    let _ = mb3.set_region_results(body3, &[to[1]]);
    mb3.set_entry(fid3);
    let m_eff = mb3.finish();
    let out_eff = fuse_stream_pipelines(&m_eff, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(
        out_eff.report.skipped_sites[0].reason,
        SkipReason::EffectfulPredicate
    );

    // 4. ParBool temporal boundary inside consumer.
    let mut mb4 = ModuleBuilder::new();
    let (fid4, body4, ps4) = mb4
        .begin_function(
            interner.intern("par"),
            &[ParamSpec::new(fa_int())],
            true,
            sp(),
        )
        .unwrap();
    let st4 = emit_stage_map(
        &mut mb4,
        body4,
        ps4[0],
        PrimOp::ArrayLen,
        PrimOp::ArrayGet,
        1,
    );
    let (_, c0) = mb4
        .emit_const(body4, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, c1) = mb4
        .emit_const(body4, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap();
    let (_, len) = mb4
        .emit_prim(body4, PrimOp::ArrayLen, &[st4], fi(), sp())
        .unwrap();
    let (tb4, tps4) = mb4
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap();
    let (_, el4) = mb4
        .emit_prim(tb4, PrimOp::ArrayGet, &[st4, tps4[0]], fi(), sp())
        .unwrap();
    let (pb0, _) = mb4.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
    let (_, tr) = mb4
        .emit_const(pb0, ConstVal::Bool(true), fb(), sp())
        .unwrap();
    let _ = mb4.set_region_results(pb0, &[tr]);
    let (pb1, _) = mb4.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
    let (_, tr2) = mb4
        .emit_const(pb1, ConstVal::Bool(true), fb(), sp())
        .unwrap();
    let _ = mb4.set_region_results(pb1, &[tr2]);
    let _ = mb4.emit_par_bool(tb4, ParBoolOp::And, false, &[], &[pb0, pb1], fb(), sp());
    let (_, s4) = mb4
        .emit_prim(tb4, PrimOp::Add, &[tps4[1], el4], fi(), sp())
        .unwrap();
    let (_, ni4) = mb4
        .emit_prim(tb4, PrimOp::Add, &[tps4[0], c1], fi(), sp())
        .unwrap();
    let (_, ct4) = mb4
        .emit_prim(tb4, PrimOp::Lt, &[ni4, len], fb(), sp())
        .unwrap();
    let _ = mb4.set_region_results(tb4, &[ct4, ni4, s4]);
    let (_, to4) = mb4
        .emit_theta(body4, tb4, &[c0, c0], &[fi(), fi()], sp())
        .unwrap();
    let _ = mb4.set_region_results(body4, &[to4[1]]);
    mb4.set_entry(fid4);
    let m_par = mb4.finish();
    let out_par = fuse_stream_pipelines(&m_par, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(
        out_par.report.skipped_sites[0].reason,
        SkipReason::ParTemporalBoundary
    );
    let _ = (ForkMode::Inline, JoinMode::All, NodeKind::Return);
}
