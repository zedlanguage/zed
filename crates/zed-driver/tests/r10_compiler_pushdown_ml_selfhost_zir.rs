//! Rust-to-Zed differential parity for `zed/selfhost/zir/ml_kernel*.zed` (`ml_kernel`,
//! `ml_kernel_fusion`, `ml_kernel_tests`) plus 4-way stripped AOT ELF (< 1 MB) verification.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use helpers::{TestRes, assert_4way_and_elf, run_mutated_jit, run_staged_jit};
use zed_zir::ml_kernel::{
    BatchLiftPlan, KernelShape, LiftDecision, PhysDim, QUANT_PLAN_TAG, QuantFormat,
    QuantKernelPlan, ReduceChainKind, ReduceFusionPlan, ReduceSchedule, ReductionOrder,
    ScanCheckpointPlan, plans_digest,
};
use zed_zir::{FuncId, NodeId, ValueId};

fn expected_zir_probe() -> String {
    let mut digs = Vec::new();
    for f in QuantFormat::ALL {
        let p = QuantKernelPlan {
            theta: NodeId(1),
            update: NodeId(2),
            format: f,
            codec: f.canonical_codec(),
            shape: KernelShape::Gemv,
            block: f.canonical_block(),
            super_block: if f == QuantFormat::Q4K { 256 } else { 0 },
            lanes: 8,
            order: ReductionOrder::SequentialLeftToRight,
            row_parallel: true,
        };
        digs.push(p.digest());
    }
    let q_all = plans_digest(QUANT_PLAN_TAG, &digs).to_hex();
    let r = ReduceFusionPlan {
        buffer: ValueId(3),
        producer: Some(NodeId(4)),
        consumers: vec![NodeId(5), NodeId(6), NodeId(7)],
        levels: vec![0, 1, 1],
        kind: ReduceChainKind::SoftmaxWeighted,
        schedule: ReduceSchedule::LeveledRemat,
        passes_before: 4,
        passes_after: 2,
        buffer_eliminated: true,
        tile: 64,
        nest_depth: 1,
    };
    let b = BatchLiftPlan {
        outer: NodeId(1),
        inner: NodeId(2),
        batch_stride: 1,
        inner_stride: 0,
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let s = ScanCheckpointPlan {
        theta: NodeId(1),
        primal: FuncId(0),
        steps: 64,
        slots: 6,
        forward_steps: 200,
        state_dim: PhysDim::METER,
        grad_dim: PhysDim::METER.per(PhysDim::SECOND),
    };
    format!(
        "\"ok|{q_all}|{}|{}|{}|{}\"",
        r.digest().to_hex(),
        b.digest().to_hex(),
        s.digest().to_hex(),
        QuantFormat::Fp8E4M3.decode(0x7E).to_bits(),
    )
}

const PROBE_SRC: &str = r#"//! Differential probe for `zir.ml_kernel`, `zir.ml_kernel_fusion`, and `zir.ml_kernel_tests`.
import hash.digest.{Digest};
import num.error.{int_dec_str};
import num.float.{f64_to_bits};
import zir.ml_kernel.{
  QUANT_PLAN_TAG,
  QuantKernelPlan,
  plans_digest,
  quant_format_all,
  quant_format_canonical_block,
  quant_format_canonical_codec,
  quant_format_decode,
  quant_kernel_plan_digest,
};
import zir.ml_kernel_fusion.{
  BatchLiftPlan,
  ReduceFusionPlan,
  ScanCheckpointPlan,
  batch_lift_plan_digest,
  phys_dim_meter,
  phys_dim_per,
  phys_dim_second,
  reduce_fusion_plan_digest,
  scan_checkpoint_plan_digest,
};
import zir.ml_kernel_tests.{run_ml_kernel_self_tests};

/// Entry returning self-test verdict, bit-exact plan digests, and FP8 decode bits.
main() -> Utf8String {
  tag = if run_ml_kernel_self_tests() then "ok" else "fail";
  fmts = quant_format_all();
  digs = loop i {
    initial .ds: [Digest] = [];
    while i < fmts.len;
    f = fmts[i] else #outOfBounds -> #i2;
    sb = match f { #q4k -> 256, _ -> 0 };
    p = QuantKernelPlan(
      theta: 1,
      update: 2,
      format: f,
      codec: quant_format_canonical_codec(f),
      shape: #gemv,
      block: quant_format_canonical_block(f),
      super_block: sb,
      lanes: 8,
      order: #sequentialLeftToRight,
      row_parallel: true,
    );
    ds' = ds.push(quant_kernel_plan_digest(p));
  }.ds;
  q_all = plans_digest(QUANT_PLAN_TAG, digs).to_hex;
  r = ReduceFusionPlan(
    buffer: 3,
    producer: #some(4),
    consumers: [5, 6, 7],
    levels: [0, 1, 1],
    kind: #softmaxWeighted,
    schedule: #leveledRemat,
    passes_before: 4,
    passes_after: 2,
    buffer_eliminated: true,
    tile: 64,
    nest_depth: 1,
  );
  b = BatchLiftPlan(outer: 1, inner: 2, batch_stride: 1, inner_stride: 0, decision: #liftInward, lanes: 8);
  s = ScanCheckpointPlan(
    theta: 1,
    primal: 0,
    steps: 64,
    slots: 6,
    forward_steps: 200,
    state_dim: phys_dim_meter(),
    grad_dim: phys_dim_per(phys_dim_meter(), phys_dim_second()),
  );
  fp8_bits = int_dec_str(f64_to_bits(quant_format_decode(#fp8E4m3, 126)));
  tag
    ++ "|"
    ++ q_all
    ++ "|"
    ++ reduce_fusion_plan_digest(r).to_hex
    ++ "|"
    ++ batch_lift_plan_digest(b).to_hex
    ++ "|"
    ++ scan_checkpoint_plan_digest(s).to_hex
    ++ "|"
    ++ fp8_bits
}
"#;

#[test]
fn zir_ml_kernel_differential_parity_and_four_way_elf() -> TestRes {
    let expected = expected_zir_probe();
    assert_eq!(run_staged_jit("r10_zir_ml_kernel", PROBE_SRC)?, expected);
    let mutated = run_mutated_jit(
        "r10_zir_ml_kernel_mut",
        PROBE_SRC,
        "ml_kernel.zed",
        "QUANT_PLAN_TAG = 0xA1;",
        "QUANT_PLAN_TAG = 0xA9;",
    )?;
    assert_ne!(
        mutated, expected,
        "mutation negative control must change digest"
    );
    assert_4way_and_elf("r10_zir_ml_kernel_4way", PROBE_SRC, &expected)?;
    Ok(())
}
