//! Runtime-kernel scaling checks: fused quantized GEMV, decode/prefill
//! attention memory, and Revolve-checkpointed scan VJP, each with negative
//! controls.

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, allocated_bytes, black_box,
    check_scaling, keep, nlogn_ratio_limit,
};
use zed_opt::ad_opt::{RevolvePlan, plan_revolve};
use zed_opt::online_reduce_fuse::{AttnOperands, attention_fused, attention_reference};
use zed_opt::quant_gemm_fuse::{QuantOperand, quant_gemv_fused, quant_gemv_reference};
use zed_opt::vmap_batch_lift::{ceil_log2, scan_vjp_checkpointed, scan_vjp_full_tape};
use zed_zir::ml_kernel::{
    KernelShape, QuantFormat, QuantKernelPlan, ReduceChainKind, ReduceFusionPlan, ReduceSchedule,
    ReductionOrder,
};
use zed_zir::{NodeId, ValueId};

use crate::helpers::{TestRes, rand_f};
use crate::{assert_linear, log_report};

/// `O(1)` heap ceiling (`RUST_STANDARDS.md` §4).
const CONST_RATIO: f64 = 1.5;
/// `O(log n)` heap ceiling.
const LOG_RATIO: f64 = 2.0;

fn q4_plan() -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format: QuantFormat::I4,
        codec: QuantFormat::I4.canonical_codec(),
        shape: KernelShape::Gemv,
        block: 32,
        super_block: 0,
        lanes: 8,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: true,
    }
}

fn remat_plan() -> ReduceFusionPlan {
    ReduceFusionPlan {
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
    }
}

/// Owned quantized matrix (`rows x cols`).
struct QMat {
    words: Vec<i64>,
    scales: Vec<f64>,
    x: Vec<f64>,
    rows: usize,
    cols: usize,
}

fn qmat(rows: usize, cols: usize) -> QMat {
    let words = (0..rows * cols / 2)
        .map(|i| i64::try_from(i.wrapping_mul(2_654_435_761) % 256).unwrap_or(0))
        .collect();
    QMat {
        words,
        scales: rand_f(5, rows * cols / 32),
        x: rand_f(7, cols),
        rows,
        cols,
    }
}

impl QMat {
    fn op(&self) -> QuantOperand<'_> {
        QuantOperand {
            words: &self.words,
            scales: &self.scales,
            super_scales: &[],
            lut: &[],
            rows: self.rows,
            cols: self.cols,
        }
    }
}

#[test]
fn fused_quant_gemv_rows_scale_linearly() -> TestRes {
    let plan = q4_plan();
    let rep = check_scaling(
        "fused_q4_gemv_rows",
        64,
        5,
        |n| qmat(n, 256),
        |m: &QMat| {
            let y = quant_gemv_fused(&plan, &black_box(m).op(), &m.x, 1);
            keep(&y);
            y.len()
        },
    )?;
    assert_linear(&rep)?;
    assert!(matches!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

/// Owned single-query attention operands.
struct Attn {
    q: Vec<f64>,
    k: Vec<f64>,
    v: Vec<f64>,
    nq: usize,
    n: usize,
    d: usize,
}

fn attn(nq: usize, n: usize, d: usize) -> Attn {
    Attn {
        q: rand_f(3, nq * d),
        k: rand_f(5, n * d),
        v: rand_f(9, n * d),
        nq,
        n,
        d,
    }
}

impl Attn {
    fn op(&self) -> AttnOperands<'_> {
        AttnOperands {
            q: &self.q,
            k: &self.k,
            v: &self.v,
            nq: self.nq,
            n: self.n,
            d: self.d,
        }
    }
}

fn decode_report(name: &str, fused: bool) -> Result<ScalingReport, BenchError> {
    let plan = remat_plan();
    check_scaling(
        name,
        256,
        5,
        |n| attn(1, n, 16),
        |a: &Attn| {
            let op = black_box(a).op();
            let out = if fused {
                attention_fused(&plan, &op, &f64::exp)
            } else {
                attention_reference(&op, &f64::exp)
            };
            keep(&out);
            out.len()
        },
    )
}

#[test]
fn fused_decode_attention_has_constant_memory() -> TestRes {
    let rep = decode_report("fused_decode_attention", true)?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let bytes = rep.bytes_ratio.unwrap_or(f64::INFINITY);
    assert!(
        bytes <= CONST_RATIO,
        "fused decode bytes {bytes:.2}x > O(1)"
    );
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let unfused = decode_report("unfused_decode_attention", false)?;
    log_report(&unfused);
    let ub = unfused.bytes_ratio.unwrap_or(0.0);
    assert!(
        ub > CONST_RATIO,
        "negative control: unfused decode bytes {ub:.2}x must exceed O(1)"
    );
    Ok(())
}

/// Heap bytes allocated by one call of `f`.
fn bytes_of<R>(f: impl FnOnce() -> R) -> u64 {
    let before = allocated_bytes();
    let out = black_box(f());
    let after = allocated_bytes();
    drop(out);
    after.saturating_sub(before)
}

#[test]
fn prefill_memory_fused_linear_unfused_quadratic() -> TestRes {
    let plan = remat_plan();
    let (small, large) = (attn(16, 16, 8), attn(128, 128, 8));
    let fused = |a: &Attn| bytes_of(|| attention_fused(&plan, &a.op(), &f64::exp));
    let unfused = |a: &Attn| bytes_of(|| attention_reference(&a.op(), &f64::exp));
    let fr = fused(&large) as f64 / fused(&small).max(1) as f64;
    let ur = unfused(&large) as f64 / unfused(&small).max(1) as f64;
    println!("[r10_pushdown_scaling] prefill attention bytes fused={fr:.2}x unfused={ur:.2}x");
    assert!(
        fr <= zed_benchkit::PREFERRED_RATIO,
        "fused attention bytes {fr:.2}x not O(N)"
    );
    assert!(
        ur >= zed_benchkit::HARD_LIMIT_RATIO,
        "negative control: unfused must be O(N^2), got {ur:.2}x"
    );
    let q = q4_plan();
    let (qs, ql) = (qmat(64, 64), qmat(512, 512));
    let qf = |m: &QMat| bytes_of(|| quant_gemv_fused(&q, &m.op(), &m.x, 1));
    let qu = |m: &QMat| bytes_of(|| quant_gemv_reference(&q, &m.op(), &m.x));
    let qfr = qf(&ql) as f64 / qf(&qs).max(1) as f64;
    let qur = qu(&ql) as f64 / qu(&qs).max(1) as f64;
    println!("[r10_pushdown_scaling] square q4 GEMV bytes fused={qfr:.2}x unfused={qur:.2}x");
    assert!(
        qfr <= zed_benchkit::PREFERRED_RATIO,
        "fused GEMV bytes {qfr:.2}x not O(N)"
    );
    assert!(
        qur >= zed_benchkit::HARD_LIMIT_RATIO,
        "negative control: unfused GEMV must be O(N^2)"
    );
    let quad = check_scaling(
        "neg_prefill_quadratic_work",
        16,
        2,
        |n| attn(n, n, 8),
        |a: &Attn| attention_reference(&black_box(a).op(), &f64::exp).len(),
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must trip the ceiling"
    );
    Ok(())
}

/// Scan inputs plus a prebuilt Revolve plan (built outside measurement).
struct Scan {
    xs: Vec<f64>,
    plan: Option<RevolvePlan>,
}

fn scan(t: usize) -> Scan {
    let slots = usize::try_from(ceil_log2(u64::try_from(t).unwrap_or(1))).unwrap_or(1);
    Scan {
        xs: rand_f(41, t),
        plan: plan_revolve(t, slots).ok(),
    }
}

#[test]
fn checkpointed_scan_vjp_has_log_memory() -> TestRes {
    let rep = check_scaling("revolve_scan_vjp", 512, 5, scan, |s: &Scan| {
        s.plan
            .as_ref()
            .and_then(|p| scan_vjp_checkpointed(p, 0.93, 0.4, 1.5, 0.2, black_box(&s.xs)))
            .map_or(0.0, |g| black_box(g.0 + g.1))
    })?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= nlogn_ratio_limit(512, 0.0),
        "O(T log T) work exceeded"
    );
    let bytes = rep.bytes_ratio.unwrap_or(f64::INFINITY);
    assert!(
        bytes <= LOG_RATIO,
        "checkpoint bytes {bytes:.2}x > O(log T)"
    );
    let tape = check_scaling(
        "full_tape_scan_vjp",
        512,
        5,
        |t| rand_f(41, t),
        |xs: &Vec<f64>| {
            let g = scan_vjp_full_tape(0.93, 0.4, 1.5, 0.2, black_box(xs));
            black_box(g.0 + g.1)
        },
    )?;
    log_report(&tape);
    let tb = tape.bytes_ratio.unwrap_or(0.0);
    assert!(
        tb > LOG_RATIO,
        "negative control: full tape bytes {tb:.2}x must exceed O(log T)"
    );
    Ok(())
}
