//! Core-0 Hardware-PMU `1x -> 8x` scaling, BEFORE/AFTER fused-vs-unfused verification,
//! and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//! for ML compiler-pushdown passes (`online_reduce_fuse`, `quant_gemm_fuse`, `vmap_batch_lift`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_opt::ad_opt::plan_revolve;
use zed_opt::online_reduce_fuse::{
    AttnOperands, EpilogueOperands, attention_fused, attention_reference, epilogue_norm_fused,
    epilogue_norm_reference,
};
use zed_opt::quant_gemm_fuse::{QuantOperand, quant_gemv_fused, quant_gemv_reference};
use zed_opt::vmap_batch_lift::{
    batched_contract_lifted, batched_contract_reference, scan_vjp_checkpointed, scan_vjp_full_tape,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ml_kernel::{
    BatchLiftPlan, KernelShape, LiftDecision, QuantFormat, QuantKernelPlan, ReduceChainKind,
    ReduceFusionPlan, ReduceSchedule, ReductionOrder,
};
use zed_zir::{NodeId, ValueId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const ML_PUSHDOWN_ZED_SRC: &str = r#"
online_softmax_dot(n: int[1..=65536]) -> int {
  st = loop i {
    initial .m = -1000000;
    initial .wsum = 0;
    initial .acc = 0;
    while i < n;
    s = (i * 17 + 3) mod 29;
    v = (i * 7 + 5) mod 13;
    nm = if s > m then s else m;
    w = 1 + (s - nm + 32);
    m' = nm;
    wsum' = wsum + w;
    acc' = acc + w * v;
  };
  st.acc div (if st.wsum == 0 then 1 else st.wsum) else #divByZero -> 0
}

quant_i4_gemv_scalar(n: int[1..=65536]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  word = (i * 31 + 7) mod 256;
  scale = 1 + ((i div 8) mod 5);
  q0 = bitAnd(word, 15) - 8;
  q1 = bitAnd(shr(word, 4), 15) - 8;
  x0 = (i * 3 + 1) mod 11;
  x1 = (i * 5 + 2) mod 11;
  acc' = acc + scale * (q0 * x0 + q1 * x1);
}.acc;

vmap_batched_scan(n: int[1..=65536]) -> int = loop i {
  initial .h = 1;
  initial .tot = 0;
  while i < n;
  x = (i * 13 + 7) mod 19;
  nh = (h * 3 + x * 2) mod 10007;
  h' = nh;
  tot' = tot + nh;
}.tot;

main() -> int = online_softmax_dot(16) + quant_i4_gemv_scalar(16) + vmap_batched_scan(16);
"#;

#[test]
fn ml_pushdown_4way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "perf_ml_pushdown_4way",
        ML_PUSHDOWN_ZED_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );
    Ok(())
}

fn assert_linear(rep: &ScalingReport, expect_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work {:.2}x failed Linear(min=4.0)",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{} bytes check {:?} failed",
        rep.name,
        expect_bytes
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(br <= PREFERRED_RATIO);
    }
}

#[test]
fn pmu_ml_pushdown_kernels_parity_and_zero_alloc_zed_jit() -> TestRes {
    // 1. Bit-exact parity across all 3 ML pushdown passes (online_reduce, quant_gemm, vmap_batch).
    let (nq, n, d) = (2usize, 32usize, 8usize);
    let q: Vec<f64> = (0..nq * d).map(|i| ((i % 7) as f64 - 3.0) * 0.1).collect();
    let k: Vec<f64> = (0..n * d).map(|i| ((i % 5) as f64 - 2.0) * 0.1).collect();
    let v: Vec<f64> = (0..n * d).map(|i| ((i % 9) as f64 - 4.0) * 0.1).collect();
    let attn_op = AttnOperands {
        q: &q,
        k: &k,
        v: &v,
        nq,
        n,
        d,
    };
    let ref_attn = attention_reference(&attn_op, &f64::exp);
    let plan_remat = ReduceFusionPlan {
        buffer: ValueId(0),
        producer: Some(NodeId(1)),
        consumers: vec![NodeId(2), NodeId(3), NodeId(4)],
        levels: vec![0, 1, 1],
        kind: ReduceChainKind::SoftmaxWeighted,
        schedule: ReduceSchedule::LeveledRemat,
        passes_before: 4,
        passes_after: 2,
        buffer_eliminated: true,
        tile: 64,
        nest_depth: 1,
    };
    assert_eq!(attention_fused(&plan_remat, &attn_op, &f64::exp), ref_attn);

    let w_ep: Vec<f64> = (0..32 * 8).map(|i| ((i % 5) as f64 - 2.0) * 0.25).collect();
    let b_ep: Vec<f64> = (0..32).map(|i| (i as f64) * 0.05).collect();
    let x_ep: Vec<f64> = (0..8).map(|i| (i as f64) * 0.1 + 0.5).collect();
    let ep_op = EpilogueOperands {
        w: &w_ep,
        b: &b_ep,
        x: &x_ep,
        rows: 32,
        cols: 8,
        eps: 1e-5,
    };
    assert_eq!(
        epilogue_norm_fused(&ep_op, &|z| z.max(0.0)),
        epilogue_norm_reference(&ep_op, &|z| z.max(0.0))
    );

    let qplan = QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format: QuantFormat::I4,
        codec: QuantFormat::I4.canonical_codec(),
        shape: KernelShape::Gemv,
        block: QuantFormat::I4.canonical_block(),
        super_block: 0,
        lanes: 8,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: true,
    };
    let words: Vec<i64> = (0..32)
        .map(|i| 0x1234_5678_9abc_def0_u64 as i64 ^ i)
        .collect();
    let scales: Vec<f64> = (0..32).map(|i| 0.0625 * ((i % 4) + 1) as f64).collect();
    let x_q: Vec<f64> = (0..16).map(|i| (i as f64 - 7.5) * 0.1).collect();
    let qop = QuantOperand {
        words: &words,
        scales: &scales,
        super_scales: &[],
        lut: &[],
        rows: 16,
        cols: 16,
    };
    assert_eq!(
        quant_gemv_fused(&qplan, &qop, &x_q, 1),
        quant_gemv_reference(&qplan, &qop, &x_q)
    );

    let bplan = BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: 0,
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let x_b: Vec<f64> = (0..8 * 16).map(|i| (i as f64) * 0.05).collect();
    let w_b: Vec<f64> = (0..8).map(|i| (i as f64) * 0.1 - 0.3).collect();
    assert_eq!(
        batched_contract_lifted(&bplan, &x_b, &w_b, 16, &|z| z * z),
        batched_contract_reference(&x_b, &w_b, 16, &|z| z * z)
    );
    let xs_s: Vec<f64> = (0..32).map(|i| (i as f64) * 0.1).collect();
    let rplan = plan_revolve(32, 6).expect("revolve plan");
    assert_eq!(
        scan_vjp_checkpointed(&rplan, 0.9, 0.5, 1.0, 0.25, &xs_s),
        Some(scan_vjp_full_tape(0.9, 0.5, 1.0, 0.25, &xs_s))
    );

    // 2. Core-0 PMU 1x -> 8x scaling on fused zero-alloc compiled Zed ML kernels (ExpectZero!).
    let unit = compile_source_with_mode(
        "perf_ml_pushdown_jit",
        ML_PUSHDOWN_ZED_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    for (name, fn_name) in [
        (
            "ml_online_softmax_dot_zero_alloc_512_to_4096",
            "online_softmax_dot",
        ),
        (
            "ml_quant_i4_gemv_zero_alloc_512_to_4096",
            "quant_i4_gemv_scalar",
        ),
        (
            "ml_vmap_batched_scan_zero_alloc_512_to_4096",
            "vmap_batched_scan",
        ),
    ] {
        let sym = unit.interner.get(fn_name).ok_or("missing fn sym")?;
        let rep = check_scaling_fresh(
            name,
            512,
            3,
            |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
            |(n, mut ctx)| {
                let arg = OwnedWord::int(n as i64);
                let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg]).expect("jit");
                let v = out
                    .as_ref(&ctx.heap)
                    .expect("ref")
                    .as_word()
                    .as_int()
                    .expect("int");
                ctx.heap.release(out).expect("release");
                assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {fn_name}");
                black_box(v);
            },
        )?;
        assert_linear(&rep, BytesExpectation::ExpectZero);
    }
    Ok(())
}

#[test]
fn pmu_ml_pushdown_negative_controls_fail_closed() {
    let quad = check_scaling_fresh(
        "ml_pushdown_neg_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling_fresh(
        "ml_pushdown_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("linear alloc succeeds");
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
}
