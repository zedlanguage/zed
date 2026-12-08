//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`RetiredInstructions` +
//! `CountingAllocator`), zero-allocation [`ThroughputReport`] measurements,
//! checked-in `zed.pins` / `@equivalent` autotuning manifest verification, and
//! explicit negative controls for `R7-02b/simd-verify`.

#![forbid(unsafe_code)]

#[path = "r7_simd_place_scaling/fixtures.rs"]
mod fixtures;
#[path = "r7_simd_place_scaling/manifest.rs"]
mod manifest;

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    ThroughputReport, ThroughputUnit, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh, keep,
};
use zed_codegen::OptLevel;
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, PolyEvalScheme, RemezFuncKind, RemezSpec,
    compile_approx_kernel_jit, exec_approx_f64_jit, select_remez_plan,
};
use zed_codegen::quant_simd::{
    Int8DotMode, QuantKernelOp, QuantKernelPlan, compile_quant_kernel_jit,
};
use zed_codegen::simd::{
    FastDivParams, SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, compile_simd_kernel_jit,
};
use zed_codegen::strategy::TargetKind;
use zed_opt::placement::{PlacementConfig, PlacementProfile, plan_placement};
use zed_opt::rpc_cut::solve_rpc_cut;
use zed_opt::{ForkPlanConfig, classify_fork_mode, plan_module_par_forks};
use zed_rt::dag_exec::{DagChunkOutcome, DagExecScratch, execute_dag_serial_with_scratch};
use zed_zir::WorkQuantum;

use self::fixtures::{
    build_dag_exec_plan, build_ddg_placement_module, build_par_fork_sites_module,
    build_rpc_chain_graph,
};
use self::manifest::verify_zed_pins_and_equivalent_manifest;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const O1_CAP: f64 = 1.5;

const LINEAR_WORK: WorkExpectation = WorkExpectation::Linear { min_ratio: 4.0 };
const O1_WORK: WorkExpectation = WorkExpectation::Sublinear { max_ratio: O1_CAP };

fn assert_scaling_and_throughput(
    report: &ScalingReport,
    work: WorkExpectation,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
    tp: Option<(ThroughputUnit, u64, u64)>,
) -> TestRes {
    report.assert_work(work)?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "{}: work_ratio {:.2}x > {max_work:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes_ratio {:.2}x > {max_bytes:.2}x",
            report.name,
            br
        );
    }
    if let Some((unit, c_small, c_large)) = tp {
        let tr = report.throughput(unit, c_small, c_large)?;
        assert!(tr.instr_per_unit_small > 0.0 && tr.instr_per_unit_large > 0.0);
        eprintln!(
            "[r7_simd_place_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {}), throughput=[{tr}]",
            report.name,
            report.metric,
            report.work_ratio,
            report.work_small,
            report.work_large,
            report.bytes_ratio,
            report.bytes_small,
            report.bytes_large,
        );
    } else {
        eprintln!(
            "[r7_simd_place_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
            report.name,
            report.metric,
            report.work_ratio,
            report.work_small,
            report.work_large,
            report.bytes_ratio,
            report.bytes_small,
            report.bytes_large,
        );
    }
    Ok(())
}

fn bench_simd_axpy() -> Result<ScalingReport, Box<dyn Error>> {
    let axpy_plan = SimdKernelPlan::new(
        "r7_scale_axpy_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let axpy_k = compile_simd_kernel_jit(&axpy_plan, OptLevel::Fast)?;
    let n_simd = 1024usize;
    let rep_simd = check_scaling_fresh(
        "r7_simd_axpy_f64_1024_to_8192",
        n_simd,
        RUNS,
        |n| {
            let x: Vec<f64> = (0..n).map(|i| (i as f64) * 0.25).collect();
            let y: Vec<f64> = (0..n).map(|i| (i as f64) * -0.5).collect();
            (x, y, vec![0.0f64; n])
        },
        |(x, y, mut out)| {
            for _ in 0..8 {
                let _ = axpy_k.exec_axpy_f64(black_box(1.75), &x, &y, &mut out);
            }
            keep(&out);
            (x, y, out)
        },
    )?;
    assert_scaling_and_throughput(
        &rep_simd,
        LINEAR_WORK,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Flops,
            (n_simd * 2 * 8) as u64,
            (n_simd * 8 * 2 * 8) as u64,
        )),
    )?;
    Ok(rep_simd)
}

fn bench_quant_i8_dot() -> TestRes {
    let q_plan = QuantKernelPlan::new(
        "r7_scale_i8_dot",
        TargetKind::X86_64Avx2,
        QuantKernelOp::Int8WideDot {
            mode: Int8DotMode::SignedSigned,
            require_hw_vnni_sdot: false,
        },
        true,
        true,
    )?;
    let q_k = compile_quant_kernel_jit(&q_plan, OptLevel::Fast)?;
    let n_q = 2048usize;
    let rep_quant = check_scaling(
        "r7_quant_i8_dot_2048_to_16384",
        n_q,
        RUNS,
        |n| {
            let qa: Vec<i8> = (0..n).map(|i| ((i * 7) % 127) as i8).collect();
            let qb: Vec<i8> = (0..n).map(|i| ((i * 11) % 127) as i8).collect();
            (qa, qb)
        },
        |(qa, qb)| {
            let mut acc = 0i64;
            for _ in 0..8 {
                acc = acc.wrapping_add(q_k.exec_i8_dot_ss(qa, qb).unwrap_or(0));
            }
            acc
        },
    )?;
    assert_scaling_and_throughput(
        &rep_quant,
        LINEAR_WORK,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Elements,
            (n_q * 8) as u64,
            (n_q * 8 * 8) as u64,
        )),
    )
}

fn bench_approx_remez() -> TestRes {
    let dom = ApproxDomain::new(-0.34, 0.34)?;
    let approx_plan = select_remez_plan(
        "r7_scale_remez_exp",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: dom,
            budget: ApproxBudget::Abs(1e-5),
            scheme: PolyEvalScheme::Estrin,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    let approx_k = compile_approx_kernel_jit(&approx_plan, OptLevel::Fast)?;
    let n_ap = 512usize;
    let rep_approx = check_scaling_fresh(
        "r7_approx_remez_exp_512_to_4096",
        n_ap,
        RUNS,
        |n| {
            let ax: Vec<f64> = (0..n)
                .map(|i| -0.3 + 0.6 * (i as f64) / (n as f64))
                .collect();
            (ax, vec![0.0f64; n])
        },
        |(ax, mut ay)| {
            for _ in 0..4 {
                let _ = exec_approx_f64_jit(&approx_k, &ax, &mut ay);
            }
            keep(&ay);
            (ax, ay)
        },
    )?;
    assert_scaling_and_throughput(
        &rep_approx,
        LINEAR_WORK,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Elements,
            (n_ap * 4) as u64,
            (n_ap * 8 * 4) as u64,
        )),
    )
}

fn bench_place_and_rpc() -> TestRes {
    let p_cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    let rep_place = check_scaling(
        "r7_place_and_rpc_cut_32_to_256",
        32,
        RUNS,
        |n| {
            let pm = build_ddg_placement_module(n).ok();
            let g = build_rpc_chain_graph(n);
            (pm, g)
        },
        |(pm, g)| {
            let pp = pm.as_ref().map(|m| plan_placement(m, None, &p_cfg));
            let rc = solve_rpc_cut(g);
            (pp, rc)
        },
    )?;
    assert_scaling_and_throughput(
        &rep_place,
        LINEAR_WORK,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((ThroughputUnit::Elements, 32, 256)),
    )
}

fn bench_par_fork_and_dag(pf_cfg: &ForkPlanConfig) -> TestRes {
    let rep_pf_plan = check_scaling(
        "r7_par_fork_plan_16_to_128",
        16,
        RUNS,
        |n| build_par_fork_sites_module(n).ok(),
        |pm| pm.as_ref().map(|m| plan_module_par_forks(m, pf_cfg)),
    )?;
    assert_scaling_and_throughput(
        &rep_pf_plan,
        LINEAR_WORK,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((ThroughputUnit::Elements, 16, 128)),
    )?;

    let rep_dag = check_scaling_fresh(
        "r7_dag_exec_zero_alloc_64_to_512",
        64,
        RUNS,
        |n| {
            let plan = build_dag_exec_plan(n).ok();
            let scr = plan.as_ref().map(DagExecScratch::for_plan);
            (plan, scr)
        },
        |(plan, mut scr)| {
            let mut acc = 0u64;
            if let (Some(p), Some(s)) = (plan.as_ref(), scr.as_mut()) {
                let _ = execute_dag_serial_with_scratch(
                    p,
                    s,
                    |cid| {
                        acc = acc.wrapping_add(cid as u64);
                        DagChunkOutcome::<()>::Ok
                    },
                    |_| {},
                );
            }
            (acc, plan, scr)
        },
    )?;
    assert_scaling_and_throughput(
        &rep_dag,
        LINEAR_WORK,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((ThroughputUnit::Elements, 64, 512)),
    )
}

fn bench_o1_and_neg_controls(pf_cfg: &ForkPlanConfig, rep_simd: &ScalingReport) -> TestRes {
    let fd7 = FastDivParams::compute(7)?;
    let q_const = WorkQuantum::constant(40, 60, 0);
    let rep_o1 = check_scaling(
        "r7_classify_and_fastdiv_o1",
        64,
        RUNS,
        |n| (0..n).map(|i| (i as i64) * 1000 - 33).collect::<Vec<i64>>(),
        |table| {
            let mut acc = 0i64;
            let stride = (table.len() / 64).max(1);
            for k in 0..64usize {
                let x = table[k * stride];
                let (q, r) = fd7.eval_ref(black_box(x));
                let m = classify_fork_mode(&[q_const, q_const], pf_cfg.target.tau_fork_us, false);
                acc = acc.wrapping_add(q ^ r ^ (m as i64));
            }
            acc
        },
    )?;
    assert_scaling_and_throughput(
        &rep_o1,
        O1_WORK,
        BytesExpectation::ExpectZero,
        O1_CAP,
        O1_CAP,
        None,
    )?;

    assert!(rep_simd.assert_work(O1_WORK).is_err());
    assert!(rep_o1.assert_work(LINEAR_WORK).is_err());
    assert!(rep_o1.assert_bytes(BytesExpectation::MustAllocate).is_err());

    let neg_quad = check_scaling(
        "r7_neg_ctrl_quadratic",
        128,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    acc = black_box(acc.wrapping_add(i.wrapping_mul(j) ^ 0x9E37_79B9_7F4A_7C15));
                }
            }
            acc
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "r7_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| (0..n as u64).collect::<Vec<u64>>(),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        ThroughputReport::from_scaling(rep_simd, ThroughputUnit::Flops, 0, 100),
        Err(BenchError::InvalidSize { .. })
    ));
    Ok(())
}

#[test]
fn r7_simd_place_pmu_scaling_throughput_and_negative_controls() -> TestRes {
    let pf_cfg = ForkPlanConfig::default();
    let rep_simd = bench_simd_axpy()?;
    bench_quant_i8_dot()?;
    bench_approx_remez()?;
    bench_place_and_rpc()?;
    bench_par_fork_and_dag(&pf_cfg)?;
    bench_o1_and_neg_controls(&pf_cfg, &rep_simd)?;
    verify_zed_pins_and_equivalent_manifest()
}
