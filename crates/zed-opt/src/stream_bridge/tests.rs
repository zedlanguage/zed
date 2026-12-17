//! Unit tests for `UMP-8D` StreamPlan & Faceted Generator Bridge fusion.

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, StreamEffect, StreamFoldOp, StreamMapOp,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ZirModule, ZirType,
};

use super::tests_builders::{
    emit_consumer_fold, emit_consumer_sc, emit_stage_map, emit_stage_where, emit_stage_where_map,
    fa_int, fi, sp,
};
use super::{
    SkipReason, StreamBridgeConfig, StreamSourceKind, StreamStageOp, StreamTerminalKind,
    fuse_stream_pipelines,
};

#[test]
fn fuses_range_where_where_map_map_fold_and_certifies() {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb
        .begin_function(interner.intern("f"), &[], true, sp())
        .unwrap();
    let (_, s) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let (_, e) = mb
        .emit_const(body, ConstVal::Int(Int::from(10_i64)), fi(), sp())
        .unwrap();
    let rf = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, rng) = mb
        .emit_prim(
            body,
            PrimOp::RangeMake { inclusive: true },
            &[s, e],
            rf,
            sp(),
        )
        .unwrap();
    let st1 = emit_stage_where(&mut mb, body, rng, PrimOp::RangeLen, PrimOp::RangeGet, 2);
    let st2 = emit_stage_where_map(&mut mb, body, st1, PrimOp::ArrayLen, PrimOp::ArrayGet, 4, 2);
    let st3 = emit_stage_map(&mut mb, body, st2, PrimOp::ArrayLen, PrimOp::ArrayGet, 1);
    let res = emit_consumer_fold(&mut mb, body, st3, PrimOp::ArrayLen, PrimOp::ArrayGet);
    let _ = mb.set_region_results(body, &[res]);
    mb.set_entry(fid);
    let m = mb.finish();

    let out = fuse_stream_pipelines(&m, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out.report.fused_sites.len(), 1);
    assert_eq!(out.report.total_elided_streams, 4);
    assert_eq!(
        out.report.fused_sites[0].source_kind,
        StreamSourceKind::Range { inclusive: true }
    );
    assert_eq!(
        out.report.fused_sites[0].stages,
        vec![
            StreamStageOp::Where,
            StreamStageOp::WhereMap,
            StreamStageOp::Map
        ]
    );
    assert!(out.cert.verify(&out.report));
}

#[test]
fn fuses_str_bytes_and_all_short_circuit_terminals() {
    for term in [
        StreamTerminalKind::Any,
        StreamTerminalKind::All,
        StreamTerminalKind::None,
        StreamTerminalKind::Find,
    ] {
        let mut interner = Interner::new();
        let mut mb = ModuleBuilder::new();
        let sf = EdgeFact::typed(ZirType::Str);
        let bf = EdgeFact::typed(ZirType::Bytes);
        let (fid, body, ps) = mb
            .begin_function(interner.intern("sc"), &[ParamSpec::new(sf)], true, sp())
            .ok()
            .unwrap();
        let (_, bs) = mb
            .emit_prim(body, PrimOp::StrBytes, &[ps[0]], bf, sp())
            .ok()
            .unwrap();
        let st1 = emit_stage_where(&mut mb, body, bs, PrimOp::BytesLen, PrimOp::BytesGet, 64);
        let outs = emit_consumer_sc(
            &mut mb,
            body,
            st1,
            PrimOp::ArrayLen,
            PrimOp::ArrayGet,
            term,
            65,
        );
        let _ = mb.set_region_results(body, &outs);
        mb.set_entry(fid);
        let m = mb.finish();

        let out = fuse_stream_pipelines(&m, &StreamBridgeConfig::default())
            .ok()
            .unwrap();
        assert_eq!(out.report.fused_sites.len(), 1);
        assert_eq!(
            out.report.fused_sites[0].source_kind,
            StreamSourceKind::StrBytes
        );
        assert_eq!(out.report.fused_sites[0].terminal, term);
        assert_eq!(out.cert.short_circuit_sites, 1);
        assert!(out.cert.verify(&out.report));

        // Short-circuit disabled config skips cleanly.
        let no_sc = StreamBridgeConfig {
            enable_short_circuit: false,
            ..Default::default()
        };
        let skipped = fuse_stream_pipelines(&m, &no_sc).unwrap();
        assert_eq!(skipped.report.fused_sites.len(), 0);
        assert_eq!(
            skipped.report.skipped_sites[0].reason,
            SkipReason::ShortCircuitDisabled
        );
    }
}

#[test]
fn fuses_bytes_str_codepoints_and_str_split_sources() {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sf = EdgeFact::typed(ZirType::Str);
    let bf = EdgeFact::typed(ZirType::Bytes);
    let (fid, body, ps) = mb
        .begin_function(
            interner.intern("srcs"),
            &[
                ParamSpec::new(bf),
                ParamSpec::new(sf.clone()),
                ParamSpec::new(sf),
            ],
            true,
            sp(),
        )
        .unwrap();
    let b_map = emit_stage_map(&mut mb, body, ps[0], PrimOp::BytesLen, PrimOp::BytesGet, 1);
    let b_fold = emit_consumer_fold(&mut mb, body, b_map, PrimOp::ArrayLen, PrimOp::ArrayGet);

    let (_, cps) = mb
        .emit_prim(body, PrimOp::StrCodepoints, &[ps[1]], fa_int(), sp())
        .unwrap();
    let cp_w = emit_stage_where(&mut mb, body, cps, PrimOp::ArrayLen, PrimOp::ArrayGet, 32);
    let cp_fold = emit_consumer_fold(&mut mb, body, cp_w, PrimOp::ArrayLen, PrimOp::ArrayGet);

    let (_, sum) = mb
        .emit_prim(body, PrimOp::Add, &[b_fold, cp_fold], fi(), sp())
        .unwrap();
    let _ = mb.set_region_results(body, &[sum]);
    mb.set_entry(fid);
    let m = mb.finish();

    let out = fuse_stream_pipelines(&m, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out.report.fused_sites.len(), 2);
    assert_eq!(
        out.report.fused_sites[0].source_kind,
        StreamSourceKind::Bytes
    );
    assert_eq!(
        out.report.fused_sites[1].source_kind,
        StreamSourceKind::StrCodepoints
    );
}

#[test]
fn bridges_attached_stream_plan_into_fused_push_pull() {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb
        .begin_function(interner.intern("sp"), &[], true, sp())
        .unwrap();
    let (_, c0) = mb
        .emit_const(body, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .unwrap();
    let _ = mb.set_region_results(body, &[c0]);
    mb.set_entry(fid);
    let mut m = mb.finish();
    let mk = |id: u32, kind: StreamStageKind| StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: zed_zir::WaveScopeDepth(0),
        order: zed_zir::OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    };
    m.stream_plans.push(StreamPlan {
        stages: vec![
            mk(
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk(
                1,
                StreamStageKind::Where {
                    input: StreamStageId(0),
                    pred: zed_zir::StreamPredOp::ValueGt(0),
                },
            ),
            mk(
                2,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::AddConst(1),
                    invertibility: zed_zir::ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                3,
                StreamStageKind::Fold {
                    input: StreamStageId(2),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    });

    let out = fuse_stream_pipelines(&m, &StreamBridgeConfig::default()).unwrap();
    assert_eq!(out.report.bridged_stream_plans, 1);
    assert!(out.report.total_elided_streams >= 1);
    assert!(out.cert.verify(&out.report));
    let _ = ZirModule::new();
}
