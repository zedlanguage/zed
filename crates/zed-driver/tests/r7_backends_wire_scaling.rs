//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for wired
//! `R7-02b` codegen backends (`simd`, `quant_simd`, `approx_math`, `abi_dual`,
//! `par_fork_plan`, `placement`, `bilinear_lower`) and `R9-04b` `intrinsic_vec`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r7_backends_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::abi_dual::{
    AbiBoundaryKind, BuildProfile, DualLoweringConfig, plan_module_dual_lowering,
};
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, PolyEvalScheme, RemezFuncKind, RemezSpec,
    exec_approx_f64_jit, select_remez_plan,
};
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, Int8DotMode, LutQuantFormat, QuantKernelOp,
    QuantKernelPlan,
};
use zed_codegen::simd::{SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode};
use zed_codegen::ssa_par_fork::audit_module_par_forks;
use zed_codegen::ssa_vec_backends::{
    active_x86_isa_tier, compile_gated_approx_kernel, compile_gated_quant_kernel,
    compile_gated_simd_kernel, isa_tier_supported, niche_boundary_fast_check, quant_isa_gate_ok,
};
use zed_codegen::strategy::{TargetKind, supports_par_fork};
use zed_codegen::{OptLevel, X86IsaTier};
use zed_driver::middle_end::vector_par_pass::{VectorParConfig, analyze_module_vector_par};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, DagExecScratch, execute_dag_serial_with_scratch,
};
use zed_zir::{DomainSummary, IntInterval, ZirModule, ZirType, cpu_feat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct PreparedUnit {
    module: ZirModule,
    interner: Interner,
}

fn generate_backend_program(n: usize) -> String {
    let mut src = String::with_capacity(n * 220 + 128);
    for i in 0..n {
        let _ = writeln!(
            src,
            "loop_{i}(k: int) -> int = loop {{ \
                initial j = 0; initial acc = {i}; \
                while j < k; acc' = acc + j * 3 + 1; j' = j + 1; \
            }}.acc;\n\
            cmul_{i}(a0: int, a1: int, b0: int, b1: int) -> (int, int) = \
                (a0 * b0 - a1 * b1 + {i}, a0 * b1 + a1 * b0);"
        );
    }
    src.push_str("main() -> int = loop_0(4);\n");
    src
}

fn prepare_compiled(n: usize) -> Result<PreparedUnit, Box<dyn Error>> {
    let src = generate_backend_program(n);
    let unit = compile_source(
        "r7_wire_scale.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let module = unit
        .residual()
        .ok_or("missing residual module")?
        .residual_module
        .clone();
    Ok(PreparedUnit {
        module,
        interner: unit.interner,
    })
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r7_backends_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn r7_wire_middle_end_vector_par_passes_1x_to_8x_pmu_scaling() -> BenchRes {
    let small = prepare_compiled(12)?;
    let large = prepare_compiled(96)?;
    let cfg = VectorParConfig::default();

    let b_s = analyze_module_vector_par(&small.module, &small.interner, &cfg)?;
    let b_l = analyze_module_vector_par(&large.module, &large.interner, &cfg)?;
    assert!(b_s.stats.vectorized_loops >= 12 && b_l.stats.vectorized_loops >= 96);
    assert!(b_s.stats.bilinear_lowerings >= 12 && b_l.stats.bilinear_lowerings >= 96);
    assert!(
        b_s.stats.placement_decisions > 0
            && b_l.stats.placement_decisions > b_s.stats.placement_decisions * 6
    );

    let rep = check_scaling(
        "r7_wire_vector_par_middle_end_12_to_96",
        12,
        3,
        |n| n == 96,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = analyze_module_vector_par(black_box(&p.module), &p.interner, &cfg);
            assert!(out.is_ok(), "analyze_module_vector_par failed");
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r7_wire_abi_dual_and_par_fork_audit_1x_to_8x_pmu_scaling() -> BenchRes {
    let small = prepare_compiled(16)?;
    let large = prepare_compiled(128)?;
    let dual_cfg = DualLoweringConfig::new(BuildProfile::Fast);

    let rep = check_scaling(
        "r7_wire_abi_dual_and_par_fork_audit_16_to_128",
        16,
        3,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let dual = plan_module_dual_lowering(black_box(&p.module), &dual_cfg);
            let audit = audit_module_par_forks(black_box(&p.module), TargetKind::X86_64Avx2, false);
            assert!(dual.is_ok() && audit.is_ok());
            black_box((dual, audit))
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r7_wire_simd_quant_approx_native_exec_1x_to_8x_pmu_scaling() -> BenchRes {
    let mask = zed_rt::host_cpu_feature_mask();
    let tier = active_x86_isa_tier(mask);

    let k_simd = compile_gated_simd_kernel(
        &SimdKernelPlan::new(
            "bench_map_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 1.5f64.to_bits(),
                bias_bits: 0.25f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        )?,
        OptLevel::Speed,
        tier,
        mask,
    )?;
    let k_fixed = compile_gated_quant_kernel(
        &QuantKernelPlan::new(
            "bench_fixed_q15",
            TargetKind::X86_64Avx2,
            QuantKernelOp::FixedSimdBinOp {
                format: FixedFormat::Q1_15,
                op: FixedBinOp::Mul,
                overflow: FixedOverflowMode::Saturating,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
        tier,
        mask,
    )?;
    let k_i8 = compile_gated_quant_kernel(
        &QuantKernelPlan::new(
            "bench_i8_dot",
            TargetKind::X86_64Avx2,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedSigned,
                require_hw_vnni_sdot: false,
            },
            true,
            true,
        )?,
        OptLevel::Speed,
        tier,
        mask,
    )?;
    let k_approx = compile_gated_approx_kernel(
        &select_remez_plan(
            "bench_exp_remez",
            RemezSpec {
                func: RemezFuncKind::Exp,
                float_kind: ApproxFloatKind::F64,
                domain: ApproxDomain::new(-0.3, 0.3)?,
                budget: ApproxBudget::Abs(5e-4),
                scheme: PolyEvalScheme::Estrin,
            },
            TargetKind::X86_64Avx2,
            false,
        )?,
        OptLevel::Speed,
        tier,
        mask,
        false,
    )?;

    let (small_n, large_n) = (1024usize, 8192usize);
    let mk_f64 = |n| {
        (0..n)
            .map(|i| -0.25 + 0.5 * ((i % 257) as f64) / 257.0)
            .collect::<Vec<_>>()
    };
    let mk_i16 = |n| {
        (0..n)
            .map(|i| ((i * 37) % 16384) as i16)
            .collect::<Vec<_>>()
    };
    let mk_i8 = |n| (0..n).map(|i| ((i * 13) % 127) as i8).collect::<Vec<_>>();

    let (fs_in, fl_in) = (mk_f64(small_n), mk_f64(large_n));
    let (mut fs_out, mut fl_out) = (vec![0.0; small_n], vec![0.0; large_n]);
    let (mut as_out, mut al_out) = (vec![0.0; small_n], vec![0.0; large_n]);
    let (qs_a, ql_a) = (mk_i16(small_n), mk_i16(large_n));
    let (qs_b, ql_b) = (mk_i16(small_n), mk_i16(large_n));
    let (mut qs_out, mut ql_out) = (vec![0i16; small_n], vec![0i16; large_n]);
    let (is_a, il_a) = (mk_i8(small_n), mk_i8(large_n));
    let (is_b, il_b) = (mk_i8(small_n), mk_i8(large_n));

    let rep = check_scaling(
        "r7_wire_simd_quant_approx_exec_1024_to_8192",
        small_n,
        5,
        |n| n == large_n,
        |&is_large| {
            let dot = if is_large {
                let _ = k_simd.exec_unary_f64(black_box(&fl_in), &mut fl_out);
                let _ = k_fixed.exec_fixed_i16(black_box(&ql_a), black_box(&ql_b), &mut ql_out);
                let _ = exec_approx_f64_jit(&k_approx, black_box(&fl_in), &mut al_out);
                keep(&fl_out);
                keep(&ql_out);
                keep(&al_out);
                k_i8.exec_i8_dot_ss(black_box(&il_a), black_box(&il_b))
            } else {
                let _ = k_simd.exec_unary_f64(black_box(&fs_in), &mut fs_out);
                let _ = k_fixed.exec_fixed_i16(black_box(&qs_a), black_box(&qs_b), &mut qs_out);
                let _ = exec_approx_f64_jit(&k_approx, black_box(&fs_in), &mut as_out);
                keep(&fs_out);
                keep(&qs_out);
                keep(&as_out);
                k_i8.exec_i8_dot_ss(black_box(&is_a), black_box(&is_b))
            };
            black_box(dot)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        O1_WORK_CAP,
    )
}

fn build_chain_dag_plan(n: usize) -> Result<DagExecPlan, Box<dyn Error>> {
    let ranks: Vec<u64> = (0..n).map(|i| ((n - i) as u64) * 10).collect();
    let edges: Vec<(u32, u32)> = (0..(n - 1)).map(|i| (i as u32, (i + 1) as u32)).collect();
    Ok(DagExecPlan::new(n, ranks, &edges, vec![n - 1])?)
}

#[test]
fn r7_wire_par_fork_dag_exec_1x_to_8x_pmu_scaling() -> BenchRes {
    let (small_n, large_n) = (32usize, 256usize);
    let plan_s = build_chain_dag_plan(small_n)?;
    let plan_l = build_chain_dag_plan(large_n)?;
    let mut scratch_s = DagExecScratch::for_plan(&plan_s);
    let mut scratch_l = DagExecScratch::for_plan(&plan_l);
    let (mut vals_s, mut vals_l) = (vec![0i64; small_n], vec![0i64; large_n]);

    let rep = check_scaling(
        "r7_wire_par_fork_dag_exec_32_to_256",
        small_n,
        5,
        |n| n == large_n,
        |&is_large| {
            let (plan, scratch, vals) = if is_large {
                (&plan_l, &mut scratch_l, &mut vals_l)
            } else {
                (&plan_s, &mut scratch_s, &mut vals_s)
            };
            let res = execute_dag_serial_with_scratch(
                plan,
                scratch,
                |cid| {
                    let prev = if cid > 0 { vals[cid - 1] } else { 0 };
                    let mut acc = prev.wrapping_add(black_box(cid as i64) + 1);
                    for k in 0..64i64 {
                        acc = acc.wrapping_mul(3).wrapping_add(k ^ 7);
                    }
                    vals[cid] = acc;
                    DagChunkOutcome::<u32>::Ok
                },
                |_| {},
            );
            assert!(res.is_ok());
            keep(vals);
            black_box(vals[vals.len() - 1])
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        O1_WORK_CAP,
    )
}

#[test]
fn r7_wire_o1_fast_path_niche_isa_gate_and_placement_probe_0b_pmu() -> BenchRes {
    let union_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(10)))]);
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100_000)));
    let masks_small = [
        cpu_feat::SSE2,
        cpu_feat::X86_V2_PLUS,
        cpu_feat::X86_V3_PLUS,
        cpu_feat::X86_V4_PLUS,
    ];
    let masks_large: Vec<u64> = (0..32).map(|i| masks_small[i % 4]).collect();

    let rep = check_scaling(
        "r7_wire_o1_fast_path_probe_4_to_32",
        4,
        7,
        |n| n == 32,
        |&is_large| {
            let slice: &[u64] = if is_large { &masks_large } else { &masks_small };
            let mut acc = 0u64;
            let q_op = QuantKernelOp::QuantLutDot {
                format: LutQuantFormat::I4,
            };
            for step in 0..64usize {
                let m = black_box(slice[step % slice.len()]);
                let tier = active_x86_isa_tier(m);
                let ok = u64::from(isa_tier_supported(tier, m))
                    + u64::from(quant_isa_gate_ok(q_op, m))
                    + u64::from(supports_par_fork(tier.target_kind(), 45))
                    + u64::from(matches!(tier, X86IsaTier::V4Plus));
                let bnd = if (step & 1) == 0 {
                    AbiBoundaryKind::InternalSsa
                } else {
                    AbiBoundaryKind::ExternalCAbi
                };
                let niche = niche_boundary_fast_check(&union_ty, Some(&dom), bnd, false);
                acc = acc
                    .wrapping_add(ok)
                    .wrapping_add(u64::from(niche.register_bytes));
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r7_wire_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "r7_wire_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r7_wire_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r7_wire_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    let sub = WorkExpectation::Sublinear {
        max_ratio: O1_WORK_CAP,
    };
    assert!(matches!(
        lin_rep.assert_work(sub),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
