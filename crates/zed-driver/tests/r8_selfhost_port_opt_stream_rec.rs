//! Rust-to-Zed differential parity for `opt.stream_fuse` and `opt.rec_fuse`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, lower_zed_to_zir_wire, wrap_glue};
use helpers::TestRes;
use zed_opt::{
    RecFuseChainSpec, RecFuseConfig, RecFuseFoldOp, RecFuseStageOp, StreamFuseConfig, StreamRow,
    optimize_rec_fuse, optimize_stream_plan, verify_rec_fuse_chain_parity,
    verify_stream_fuse_parity,
};
use zed_zir::{
    OrderTag, StreamEffect, StreamFoldOp, StreamMapOp, StreamPlan, StreamPredOp, StreamStage,
    StreamStageId, StreamStageKind, WaveScopeDepth, ZirEdgeInvertibility, encode_stream_plan,
};

#[test]
fn stream_fuse_and_rec_fuse_differential_parity() -> TestRes {
    // 1. Build a real `StreamPlan`: Source -> Map(AddConst(3)) -> Where(ValueGt(5)) -> Fold(SumWeighted).
    let plan = StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(3),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            },
            StreamStage {
                id: StreamStageId(2),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueGt(5),
                },
            },
            StreamStage {
                id: StreamStageId(3),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Fold {
                    input: StreamStageId(2),
                    op: StreamFoldOp::SumWeighted,
                },
            },
        ],
        outputs: vec![StreamStageId(3)],
    };
    let plan_wire = encode_stream_plan(&plan);
    let sf_res = optimize_stream_plan(&plan, &StreamFuseConfig::all())?;
    let mut wave = std::collections::BTreeMap::new();
    wave.insert(
        0_u32,
        vec![
            StreamRow {
                key: 1,
                val: 1,
                weight: 1,
            },
            StreamRow {
                key: 2,
                val: 4,
                weight: 1,
            },
            StreamRow {
                key: 3,
                val: 7,
                weight: 2,
            },
        ],
    );
    let sf_par = verify_stream_fuse_parity(&plan, &sf_res.optimized, &[wave])?;

    // 2. `rec_fuse`: `optimize_rec_fuse` on a lowered ZIR module + chain parity (`DeforestMapFold` + `TrmcTwoStage`).
    let src = "/// Producer-consumer scalar fn for rec_fuse.\nf(n: int) -> int = n + 1;\n";
    let (zir_mod, interner, zir_wire) = lower_zed_to_zir_wire(src)?;
    let rf_res = optimize_rec_fuse(&zir_mod, &interner, &RecFuseConfig::release())?;
    let spec_def = RecFuseChainSpec::DeforestMapFold {
        stage1: RecFuseStageOp::MapAffine { scale: 2, bias: 1 },
        fold_op: RecFuseFoldOp::Sum,
        init_acc: 0,
    };
    let spec_trmc = RecFuseChainSpec::TrmcTwoStage {
        stage1: RecFuseStageOp::MapAffine { scale: 3, bias: -1 },
        stage2: RecFuseStageOp::FilterAtLeast { threshold: 5 },
        input_unique: true,
    };
    let rf_p1 = verify_rec_fuse_chain_parity(&[1, 2, 3, 4, 5], spec_def)?;
    let rf_p2 = verify_rec_fuse_chain_parity(&[1, 2, 3, 4, 5], spec_trmc)?;

    let expected = format!(
        "{}:{}:{}|{}:{}|{}:{}|{}:{}|{}:{}",
        sf_res.stats.chains_fused,
        sf_res.cert.after_digest.to_hex(),
        sf_res.cert.cert_digest.to_hex(),
        sf_par.waves_verified,
        sf_par.after_stats.intermediate_batches_allocated,
        rf_res.stats.steps_applied,
        rf_res.cert.cert_digest.to_hex(),
        rf_p1.reference.intermediate_cell_allocs,
        rf_p1.fused.intermediate_cell_allocs,
        rf_p2.reference.intermediate_cell_allocs,
        rf_p2.fused.intermediate_cell_allocs,
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.rec_fuse.{optimize_rec_fuse};\n\
         import opt.rec_fuse.types.{rec_fuse_config_release};\n\
         import opt.rec_fuse_eval.{verify_rec_fuse_chain_parity};\n\
         import opt.stream_fuse.{optimize_stream_plan, stream_fuse_config_all};\n\
         import opt.stream_fuse_eval.{verify_stream_fuse_parity};\n\
         import opt.stream_fuse_eval_types.{StreamRow};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.stream_ir_codec.{decode_stream_plan};\n",
        r#"
/// Differential probe for `opt.stream_fuse` and `opt.rec_fuse`.
probe_stream_rec(plan_bytes: [int], zir_bytes: [int]) -> Utf8String = {
  sf_s = match decode_stream_plan(plan_bytes) {
    #err(_) -> "sdec_err",
    #ok(plan) -> match optimize_stream_plan(plan, stream_fuse_config_all()) {
      #invalidPlan(_) -> "sopt_err",
      #certVerificationFailed(_) -> "scert_err",
      sr -> {
        w0: Map(int, [StreamRow]) = Map().set(
          0,
          [
            StreamRow(key: 1, val: 1, weight: 1),
            StreamRow(key: 2, val: 4, weight: 1),
            StreamRow(key: 3, val: 7, weight: 2),
          ],
        );
        match verify_stream_fuse_parity(plan, sr.optimized, [w0]) {
          #invalidPlan(_) -> "spar_err",
          #expectedBatchInput(_) -> "spar_err",
          #parityMismatch(_, _) -> "spar_err",
          pr -> int_dec_str(sr.stats.chains_fused) ++ ":" ++ sr.cert.after_digest.to_hex
            ++ ":" ++ sr.cert.cert_digest.to_hex ++ "|" ++ int_dec_str(pr.waves_verified) ++ ":"
            ++ int_dec_str(pr.after_stats.intermediate_batches_allocated),
        }
      },
    },
  };
  rf_s = match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "zdec_err",
    (it, zm) -> match optimize_rec_fuse(zm, it, rec_fuse_config_release()) {
      #invalidZir(_) -> "rf_err",
      #verifyFailed(_) -> "rf_err",
      #parityMismatch(_) -> "rf_err",
      rr -> int_dec_str(rr.stats.steps_applied) ++ ":" ++ rr.cert.cert_digest.to_hex,
    },
  };
  p1_s = match verify_rec_fuse_chain_parity(
    [1, 2, 3, 4, 5],
    #deforestMapFold(#mapAffine(2, 1), #foldSum, 0),
  ) {
    #invalidZir(_) -> "p1_err",
    #verifyFailed(_) -> "p1_err",
    #parityMismatch(_) -> "p1_err",
    r -> int_dec_str(r.reference.intermediate_cell_allocs) ++ ":" ++ int_dec_str(r.fused.intermediate_cell_allocs),
  };
  p2_s = match verify_rec_fuse_chain_parity(
    [1, 2, 3, 4, 5],
    #trmcTwoStage(#mapAffine(3, -1), #filterAtLeast(5), true),
  ) {
    #invalidZir(_) -> "p2_err",
    #verifyFailed(_) -> "p2_err",
    #parityMismatch(_) -> "p2_err",
    r -> int_dec_str(r.reference.intermediate_cell_allocs) ++ ":" ++ int_dec_str(r.fused.intermediate_cell_allocs),
  };
  sf_s ++ "|" ++ rf_s ++ "|" ++ p1_s ++ "|" ++ p2_s
};
"#,
    );

    let oracle = Oracle::compile("laws_fuse_stream_rec", &glue, &["probe_stream_rec"])?;
    assert_eq!(
        oracle.call_str(
            "probe_stream_rec",
            &[bytes_val(&plan_wire), bytes_val(&zir_wire)],
        )?,
        expected
    );
    Ok(())
}
