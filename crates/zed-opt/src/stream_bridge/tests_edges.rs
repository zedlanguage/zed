//! Edge-case & negative-recognizer unit tests for `UMP-8D` stream bridge.

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, StreamEffect, StreamPlan,
    StreamStage, StreamStageId, StreamStageKind, ZirType,
};

use super::tests_builders::{
    emit_consumer_fold, emit_stage_map, emit_stage_where, fa_int, fb, fi, sp,
};
use super::{SkipReason, StreamBridgeConfig, StreamSourceKind, fuse_stream_pipelines};

#[test]
fn escaping_range_and_str_bytes_and_max_stages_budget_skip_cleanly() {
    let mut intr = Interner::new();

    // 1. Escaping RangeMake (returned alongside fold result).
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb
        .begin_function(intr.intern("esc_rng"), &[], true, sp())
        .unwrap();
    let (_, c0) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, c5) = mb
        .emit_const(body, ConstVal::Int(Int::from(5_i64)), fi(), sp())
        .unwrap();
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, rng) = mb
        .emit_prim(
            body,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            rng_f,
            sp(),
        )
        .unwrap();
    let st1 = emit_stage_map(&mut mb, body, rng, PrimOp::RangeLen, PrimOp::RangeGet, 1);
    let sum = emit_consumer_fold(&mut mb, body, st1, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb.set_region_results(body, &[sum, rng]);
    mb.set_entry(fid);
    let m1 = mb.finish();
    let out1 = fuse_stream_pipelines(&m1, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out1.report.fused_sites.len(), 0);
    assert_eq!(
        out1.report.skipped_sites[0].reason,
        SkipReason::EscapingIntermediate
    );

    // 2. Escaping StrBytes (returned alongside fold result).
    let mut mb2 = ModuleBuilder::new();
    let str_f = EdgeFact::typed(ZirType::Str);
    let (fid2, body2, ps2) = mb2
        .begin_function(intr.intern("esc_sb"), &[ParamSpec::new(str_f)], true, sp())
        .unwrap();
    let (_, sb) = mb2
        .emit_prim(body2, PrimOp::StrBytes, &[ps2[0]], fa_int(), sp())
        .unwrap();
    let st2 = emit_stage_map(&mut mb2, body2, sb, PrimOp::ArrayLen, PrimOp::ArrayGet, 1);
    let sum2 = emit_consumer_fold(&mut mb2, body2, st2, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb2.set_region_results(body2, &[sum2, sb]);
    mb2.set_entry(fid2);
    let m2 = mb2.finish();
    let out2 = fuse_stream_pipelines(&m2, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out2.report.fused_sites.len(), 0);
    assert_eq!(
        out2.report.skipped_sites[0].reason,
        SkipReason::EscapingIntermediate
    );

    // 3. Exceeding max_stages budget skips with BudgetExhausted.
    let mut mb3 = ModuleBuilder::new();
    let (fid3, body3, ps3) = mb3
        .begin_function(
            intr.intern("max_st"),
            &[ParamSpec::new(fa_int())],
            true,
            sp(),
        )
        .unwrap();
    let a1 = emit_stage_where(
        &mut mb3,
        body3,
        ps3[0],
        PrimOp::ArrayLen,
        PrimOp::ArrayGet,
        2,
    );
    let a2 = emit_stage_map(&mut mb3, body3, a1, PrimOp::ArrayLen, PrimOp::ArrayGet, 3);
    let sum3 = emit_consumer_fold(&mut mb3, body3, a2, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb3.set_region_results(body3, &[sum3]);
    mb3.set_entry(fid3);
    let m3 = mb3.finish();
    let cfg = StreamBridgeConfig {
        max_stages: 1,
        ..Default::default()
    };
    let out3 = fuse_stream_pipelines(&m3, &cfg).unwrap();
    assert_eq!(out3.report.fused_sites.len(), 0);
    assert_eq!(
        out3.report.skipped_sites[0].reason,
        SkipReason::BudgetExhausted
    );
}

#[test]
fn non_stream_loops_and_trivial_stream_plan_are_left_untouched() {
    let mut intr = Interner::new();
    let mut mb = ModuleBuilder::new();
    let str_f = EdgeFact::typed(ZirType::Str);
    let (fid, body, ps) = mb
        .begin_function(
            intr.intern("edge_loops"),
            &[
                ParamSpec::new(fa_int()),
                ParamSpec::new(str_f.clone()),
                ParamSpec::new(str_f),
            ],
            true,
            sp(),
        )
        .unwrap();

    // Direct StrSplit -> fold (0 intermediate stages, 0 fused stages, still exercises StrSplit).
    let fa_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let (_, parts) = mb
        .emit_prim(body, PrimOp::StrSplit, &[ps[1], ps[2]], fa_str, sp())
        .unwrap();
    let st_sp = emit_stage_map(&mut mb, body, parts, PrimOp::ArrayLen, PrimOp::ArrayGet, 1);
    let fold_sp = emit_consumer_fold(&mut mb, body, st_sp, PrimOp::ArrayLen, PrimOp::ArrayGet);

    // Non-stream Theta loop (no source access, plain integer counter with Eq cond).
    let (_, c0) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, c1) = mb
        .emit_const(body, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap();
    let (_, c5) = mb
        .emit_const(body, ConstVal::Int(Int::from(5_i64)), fi(), sp())
        .unwrap();
    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap();
    let (_, ni) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], c1], fi(), sp())
        .unwrap();
    let (_, ns) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[1], ni], fi(), sp())
        .unwrap();
    let (_, ct) = mb.emit_prim(tb, PrimOp::Eq, &[ni, c5], fb(), sp()).unwrap();
    let _ = mb.set_region_results(tb, &[ct, ni, ns]);
    let (_, to) = mb
        .emit_theta(body, tb, &[c0, c0], &[fi(), fi()], sp())
        .unwrap();

    // Non-short-circuit And loop (init is Int, not Bool) over ps[0].
    let (_, len) = mb
        .emit_prim(body, PrimOp::ArrayLen, &[ps[0]], fi(), sp())
        .unwrap();
    let (tb2, tps2) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap();
    let (_, el2) = mb
        .emit_prim(tb2, PrimOp::ArrayGet, &[ps[0], tps2[0]], fi(), sp())
        .unwrap();
    let (_, s2) = mb
        .emit_prim(tb2, PrimOp::Add, &[tps2[1], el2], fi(), sp())
        .unwrap();
    let (_, ni2) = mb
        .emit_prim(tb2, PrimOp::Add, &[tps2[0], c1], fi(), sp())
        .unwrap();
    let (_, lt2) = mb
        .emit_prim(tb2, PrimOp::Lt, &[ni2, len], fb(), sp())
        .unwrap();
    let (_, tr) = mb
        .emit_const(tb2, ConstVal::Bool(true), fb(), sp())
        .unwrap();
    let (_, and2) = mb
        .emit_prim(tb2, PrimOp::And, &[tr, lt2], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb2, &[and2, ni2, s2]);
    let (_, to2) = mb
        .emit_theta(body, tb2, &[c0, c0], &[fi(), fi()], sp())
        .unwrap();

    // Non-Lt loop over ps[0] (uses Ne instead of Lt).
    let (tb3, tps3) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap();
    let (_, el3) = mb
        .emit_prim(tb3, PrimOp::ArrayGet, &[ps[0], tps3[0]], fi(), sp())
        .unwrap();
    let (_, s3) = mb
        .emit_prim(tb3, PrimOp::Add, &[tps3[1], el3], fi(), sp())
        .unwrap();
    let (_, ni3) = mb
        .emit_prim(tb3, PrimOp::Add, &[tps3[0], c1], fi(), sp())
        .unwrap();
    let (_, ne3) = mb
        .emit_prim(tb3, PrimOp::Ne, &[ni3, len], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb3, &[ne3, ni3, s3]);
    let (_, to3) = mb
        .emit_theta(body, tb3, &[c0, c0], &[fi(), fi()], sp())
        .unwrap();

    let (_, r1) = mb
        .emit_prim(body, PrimOp::Add, &[fold_sp, to[1]], fi(), sp())
        .unwrap();
    let (_, r2) = mb
        .emit_prim(body, PrimOp::Add, &[to2[1], to3[1]], fi(), sp())
        .unwrap();
    let (_, r3) = mb
        .emit_prim(body, PrimOp::Add, &[r1, r2], fi(), sp())
        .unwrap();
    let _ = mb.set_region_results(body, &[r3]);
    mb.set_entry(fid);
    let mut m = mb.finish();

    // Attach a trivial Source-only StreamPlan (0 push-pull chains fused).
    m.stream_plans.push(StreamPlan {
        stages: vec![StreamStage {
            id: StreamStageId(0),
            region_id: 0,
            scope: zed_zir::WaveScopeDepth(0),
            order: zed_zir::OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Source {
                source_id: 7,
                initially_distinct: true,
            },
        }],
        outputs: vec![StreamStageId(0)],
    });

    let out = fuse_stream_pipelines(&m, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out.report.fused_sites.len(), 1);
    assert_eq!(
        out.report.fused_sites[0].source_kind,
        StreamSourceKind::StrSplit
    );
    assert_eq!(out.report.bridged_stream_plans, 0);
    assert!(out.cert.verify(&out.report));
}

#[test]
fn invalid_zir_and_invalid_stream_plan_return_errors() {
    let mut bad_zir = zed_zir::ZirModule::new();
    bad_zir.entry = Some(zed_zir::FuncId(99));
    assert!(fuse_stream_pipelines(&bad_zir, &StreamBridgeConfig::default()).is_err());

    let mut intr = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb
        .begin_function(intr.intern("bad_sp"), &[], true, sp())
        .unwrap();
    let (_, c0) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let _ = mb.set_region_results(body, &[c0]);
    mb.set_entry(fid);
    let mut bad_sp = mb.finish();
    bad_sp.stream_plans.push(StreamPlan {
        stages: vec![],
        outputs: vec![StreamStageId(42)],
    });
    assert!(fuse_stream_pipelines(&bad_sp, &StreamBridgeConfig::default()).is_err());
    let mut rep = super::StreamBridgeReport {
        fused_sites: Vec::new(),
        skipped_sites: Vec::new(),
        total_elided_streams: 0,
        bridged_stream_plans: 0,
    };
    assert!(super::bridge_attached_stream_plans(&mut bad_sp, &mut rep).is_err());
}

#[test]
fn covers_direct_array_fold_and_misc_non_stream_shapes() {
    let mut intr = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(intr.intern("misc"), &[ParamSpec::new(fa_int())], true, sp())
        .unwrap();

    // 1. Direct Array -> fold (0 stages, no elidable root -> Ok(None)).
    let direct_fold = emit_consumer_fold(&mut mb, body, ps[0], PrimOp::ArrayLen, PrimOp::ArrayGet);

    // 2. Loop starting at init_idx = 1 (not 0).
    let (_, c1) = mb
        .emit_const(body, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .unwrap();
    let (_, c0) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, len) = mb
        .emit_prim(body, PrimOp::ArrayLen, &[ps[0]], fi(), sp())
        .unwrap();
    let (tb1, p1) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .unwrap();
    let (_, e1) = mb
        .emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], p1[0]], fi(), sp())
        .unwrap();
    let (_, s1) = mb
        .emit_prim(tb1, PrimOp::Add, &[p1[1], e1], fi(), sp())
        .unwrap();
    let (_, n1) = mb
        .emit_prim(tb1, PrimOp::Add, &[p1[0], c1], fi(), sp())
        .unwrap();
    let (_, ct1) = mb
        .emit_prim(tb1, PrimOp::Lt, &[n1, len], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb1, &[ct1, n1, s1]);
    let (_, t1) = mb
        .emit_theta(body, tb1, &[c1, c0], &[fi(), fi()], sp())
        .unwrap();

    // 3. ArrayMake loop with non-ArrayPush/Gamma next_acc feeding a fold.
    let (_, empty_arr) = mb
        .emit_prim(body, PrimOp::ArrayMake, &[], fa_int(), sp())
        .unwrap();
    let (tb2, p2) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fa_int())],
        )
        .unwrap();
    let (_, _e2) = mb
        .emit_prim(tb2, PrimOp::ArrayGet, &[ps[0], p2[0]], fi(), sp())
        .unwrap();
    let (_, n2) = mb
        .emit_prim(tb2, PrimOp::Add, &[p2[0], c1], fi(), sp())
        .unwrap();
    let (_, ct2) = mb
        .emit_prim(tb2, PrimOp::Lt, &[n2, len], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb2, &[ct2, n2, p2[1]]);
    let (_, t2) = mb
        .emit_theta(body, tb2, &[c0, empty_arr], &[fi(), fa_int()], sp())
        .unwrap();
    let f2 = emit_consumer_fold(&mut mb, body, t2[1], PrimOp::ArrayLen, PrimOp::ArrayGet);

    // 4. And loop with init=true but keep_val != next_flag.
    let (_, tr) = mb
        .emit_const(body, ConstVal::Bool(true), fb(), sp())
        .unwrap();
    let (tb3, p3) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fb())],
        )
        .unwrap();
    let (_, e3) = mb
        .emit_prim(tb3, PrimOp::ArrayGet, &[ps[0], p3[0]], fi(), sp())
        .unwrap();
    let (_, eq3) = mb
        .emit_prim(tb3, PrimOp::Eq, &[e3, c0], fb(), sp())
        .unwrap();
    let (_, n3) = mb
        .emit_prim(tb3, PrimOp::Add, &[p3[0], c1], fi(), sp())
        .unwrap();
    let (_, lt3) = mb
        .emit_prim(tb3, PrimOp::Lt, &[n3, len], fb(), sp())
        .unwrap();
    let (_, ct3) = mb
        .emit_prim(tb3, PrimOp::And, &[tr, lt3], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb3, &[ct3, n3, eq3]);
    let (_, _t3) = mb
        .emit_theta(body, tb3, &[c0, tr], &[fi(), fb()], sp())
        .unwrap();

    // 5. Direct Array consumer passing src & len as loop-invariant Theta params (resolve_theta_param).
    let (tb4, p4) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi()),
                ParamSpec::new(fi()),
                ParamSpec::new(fa_int()),
                ParamSpec::new(fi()),
            ],
        )
        .unwrap();
    let (_, e4) = mb
        .emit_prim(tb4, PrimOp::ArrayGet, &[p4[2], p4[0]], fi(), sp())
        .unwrap();
    let (_, a4) = mb
        .emit_prim(tb4, PrimOp::Add, &[p4[1], e4], fi(), sp())
        .unwrap();
    let (_, n4) = mb
        .emit_prim(tb4, PrimOp::Add, &[p4[0], c1], fi(), sp())
        .unwrap();
    let (_, lt4) = mb
        .emit_prim(tb4, PrimOp::Lt, &[n4, p4[3]], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb4, &[lt4, n4, a4, p4[2], p4[3]]);
    let (_, t4) = mb
        .emit_theta(
            body,
            tb4,
            &[c0, c0, ps[0], len],
            &[fi(), fi(), fa_int(), fi()],
            sp(),
        )
        .unwrap();

    // 6. ArrayMake stage with non-ArrayPush/Gamma producer (ArrayMake) + And init=false non-Not.
    let (_, fl) = mb
        .emit_const(body, ConstVal::Bool(false), fb(), sp())
        .unwrap();
    let (tb5, p5) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fa_int())],
        )
        .unwrap();
    let (_, _e5) = mb
        .emit_prim(tb5, PrimOp::ArrayGet, &[ps[0], p5[0]], fi(), sp())
        .unwrap();
    let (_, n5) = mb
        .emit_prim(tb5, PrimOp::Add, &[p5[0], c1], fi(), sp())
        .unwrap();
    let (_, lt5) = mb
        .emit_prim(tb5, PrimOp::Lt, &[n5, len], fb(), sp())
        .unwrap();
    let (_, b5) = mb
        .emit_prim(tb5, PrimOp::ArrayMake, &[], fa_int(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb5, &[lt5, n5, b5]);
    let (_, t5) = mb
        .emit_theta(body, tb5, &[c0, empty_arr], &[fi(), fa_int()], sp())
        .unwrap();
    let f5 = emit_consumer_fold(&mut mb, body, t5[1], PrimOp::ArrayLen, PrimOp::ArrayGet);

    let (tb6, p6) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fb())],
        )
        .unwrap();
    let (_, e6) = mb
        .emit_prim(tb6, PrimOp::ArrayGet, &[ps[0], p6[0]], fi(), sp())
        .unwrap();
    let (_, eq6) = mb
        .emit_prim(tb6, PrimOp::Eq, &[e6, c0], fb(), sp())
        .unwrap();
    let (_, n6) = mb
        .emit_prim(tb6, PrimOp::Add, &[p6[0], c1], fi(), sp())
        .unwrap();
    let (_, lt6) = mb
        .emit_prim(tb6, PrimOp::Lt, &[n6, len], fb(), sp())
        .unwrap();
    let (_, a6) = mb
        .emit_prim(tb6, PrimOp::And, &[eq6, lt6], fb(), sp())
        .unwrap();
    let _ = mb.set_region_results(tb6, &[a6, n6, eq6]);
    let (_, _t6) = mb
        .emit_theta(body, tb6, &[c0, fl], &[fi(), fb()], sp())
        .unwrap();

    let (_, r) = mb
        .emit_prim(body, PrimOp::Add, &[direct_fold, t1[1]], fi(), sp())
        .unwrap();
    let (_, r2) = mb
        .emit_prim(body, PrimOp::Add, &[r, f2], fi(), sp())
        .unwrap();
    let (_, r3) = mb
        .emit_prim(body, PrimOp::Add, &[r2, t4[1]], fi(), sp())
        .unwrap();
    let (_, r4) = mb
        .emit_prim(body, PrimOp::Add, &[r3, f5], fi(), sp())
        .unwrap();
    let _ = mb.set_region_results(body, &[r4]);
    mb.set_entry(fid);
    let m = mb.finish();

    let cfg = StreamBridgeConfig {
        enable_stream_plans: false,
        ..Default::default()
    };
    let out = fuse_stream_pipelines(&m, &cfg).unwrap();
    assert_eq!(out.report.fused_sites.len(), 0);
}
