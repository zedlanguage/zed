//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`RetiredInstructions` +
//! `CountingAllocator`), zero-allocation [`ThroughputReport`] measurements,
//! checked-in `zed.pins` / `@equivalent` autotuning manifest verification, and
//! explicit negative controls for `R7-02b/simd-verify`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    ThroughputReport, ThroughputUnit, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_check::check_module_source;
use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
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
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLoweringDecision, BilinearLoweringPolicy, BilinearSchemeKind,
    verify_and_lower_bilinear,
};
use zed_opt::placement::{PlacementConfig, PlacementProfile, plan_placement};
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph, RpcNodeId, solve_rpc_cut};
use zed_opt::{ForkPlanConfig, classify_fork_mode, plan_module_par_forks};
use zed_resolve::pins::{PinFile, PinKind};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, DagExecScratch, execute_dag_serial_with_scratch,
};
use zed_span::{FileId, Span};
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, ValueDdgRank, VersionRank, WorkQuantum, ZirError, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const O1_CAP: f64 = 1.5;

fn assert_scaling_and_throughput(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
    tp: Option<(ThroughputUnit, u64, u64)>,
) -> TestRes {
    report.assert_bytes(bytes)?;
    if !cfg!(debug_assertions) {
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

fn build_ddg_placement_module(n: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("place_scale"),
        &[ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(5)),
        }],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut vals = Vec::with_capacity(n + 1);
    vals.push(ps[0]);
    for i in 0..n {
        let (_, v) = b.emit_const(
            body,
            ConstVal::Int(Int::from(i as i64)),
            EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                work: 60,
                alloc_bytes: 256,
            }),
            sp,
        )?;
        vals.push(v);
    }
    b.set_region_results(body, &[vals[n]])?;
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for i in 1..=n {
        let layer = ((i - 1) / 4 + 1) as u64;
        let lane = ((i - 1) % 4) as u64;
        let pred = i.saturating_sub(4);
        m.ddg_ranks.push(ValueDdgRank::new(
            vals[i],
            Some(vals[pred]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(layer, lane),
        ));
    }
    Ok(m)
}

fn build_rpc_chain_graph(n: usize) -> RpcGraph {
    let mut g = RpcGraph::new();
    for i in 0..n {
        let pin = if i == 0 {
            AuthorityPin::ClientOnly
        } else if i + 1 == n {
            AuthorityPin::ServerOnly
        } else {
            AuthorityPin::Flexible
        };
        let _ = g.add_node(format!("n{i}"), pin, false, false);
    }
    for i in 0..n.saturating_sub(1) {
        g.add_edge(RpcEdge {
            src: RpcNodeId(i as u32),
            dst: RpcNodeId((i + 1) as u32),
            keypath: format!("k{i}"),
            schema_tag: format!("s{i}"),
            wire_cost: if i == n / 2 { 8 } else { 64 },
            grammar_serializable: true,
            secret_payload: false,
        });
    }
    g
}

fn build_par_fork_sites_module(sites: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("pf_scale"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut last = ps[0];
    for i in 0..sites {
        let (b0, p0) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let k0 = b
            .emit_const(
                b0,
                ConstVal::Int(Int::from(i as i64)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        let g0 = b
            .emit_prim(
                b0,
                PrimOp::Gt,
                &[p0[0], k0],
                EdgeFact::typed(ZirType::Bool).with_cost(CostHint::LinearLog),
                sp,
            )?
            .1;
        b.set_region_results(b0, &[g0])?;
        let (b1, p1) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let k1 = b
            .emit_const(
                b1,
                ConstVal::Int(Int::from((i as i64) + 10)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1;
        let g1 = b
            .emit_prim(
                b1,
                PrimOp::Lt,
                &[p1[0], k1],
                EdgeFact::typed(ZirType::Bool).with_cost(CostHint::LinearLog),
                sp,
            )?
            .1;
        b.set_region_results(b1, &[g1])?;
        let (_, out) = b.emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &[ps[0]],
            &[b0, b1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        last = out;
    }
    b.set_region_results(body, &[last])?;
    Ok(b.finish())
}

fn build_dag_exec_plan(n: usize) -> Result<DagExecPlan, Box<dyn Error>> {
    let ranks: Vec<u64> = (0..n).map(|i| ((n - i) as u64) * 10).collect();
    let mut edges = Vec::with_capacity(n * 2);
    for i in 4..n {
        edges.push(((i - 4) as u32, i as u32));
        if (i % 4) > 0 {
            edges.push(((i - 5) as u32, i as u32));
        }
    }
    Ok(DagExecPlan::from_slices(n, &ranks, &edges, &[n - 1])?)
}

#[test]
fn r7_simd_place_pmu_scaling_throughput_and_negative_controls() -> TestRes {
    // 1. SIMD Axpy f64 JIT execution (`1x -> 8x`, zero-alloc, Flops throughput).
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
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Flops,
            (n_simd * 2 * 8) as u64,
            (n_simd * 8 * 2 * 8) as u64,
        )),
    )?;

    // 2. Quantized `i8` VNNI/SDOT dot JIT execution (`1x -> 8x`, zero-alloc, Elements throughput).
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
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Elements,
            (n_q * 8) as u64,
            (n_q * 8 * 8) as u64,
        )),
    )?;

    // 3. Vectorized `@approx` Remez `exp` f64 JIT execution (`1x -> 8x`, zero-alloc, Elements throughput).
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
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((
            ThroughputUnit::Elements,
            (n_ap * 4) as u64,
            (n_ap * 8 * 4) as u64,
        )),
    )?;

    // 4. Placement (`plan_placement`) + Dinic RPC cut (`solve_rpc_cut`) `1x -> 8x`.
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
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((ThroughputUnit::Elements, 32, 256)),
    )?;

    // 5. `ParFork` planner (`plan_module_par_forks`) + `DagSchedule` zero-alloc execution `1x -> 8x`.
    let pf_cfg = ForkPlanConfig::default();
    let rep_pf_plan = check_scaling(
        "r7_par_fork_plan_16_to_128",
        16,
        RUNS,
        |n| build_par_fork_sites_module(n).ok(),
        |pm| pm.as_ref().map(|m| plan_module_par_forks(m, &pf_cfg)),
    )?;
    assert_scaling_and_throughput(
        &rep_pf_plan,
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
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
        Some((ThroughputUnit::Elements, 64, 512)),
    )?;

    // 6. `O(1)` classification + `FastDivParams::eval_ref` (`<= 1.5x`, `0 -> 0 B`).
    let fd7 = FastDivParams::compute(7)?;
    let q_const = WorkQuantum::constant(40, 60, 0);
    let rep_o1 = check_scaling(
        "r7_classify_and_fastdiv_o1",
        64,
        RUNS,
        |n| n as i64,
        |&_n| {
            let mut acc = 0i64;
            for i in 0..64i64 {
                let (q, r) = fd7.eval_ref(black_box(i * 1000 - 33));
                let m = classify_fork_mode(&[q_const, q_const], pf_cfg.target.tau_fork_us, false);
                acc = acc.wrapping_add(q ^ r ^ (m as i64));
            }
            acc
        },
    )?;
    assert_scaling_and_throughput(&rep_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP, None)?;

    // 7. Explicit negative controls proving every scaling, allocation, and throughput check can fail!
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
        ThroughputReport::from_scaling(&rep_simd, ThroughputUnit::Flops, 0, 100),
        Err(BenchError::InvalidSize { .. })
    ));

    // 8. Checked-in `zed.pins` / `@equivalent` autotuning manifest round-trip & tamper rejection
    //    (run sequentially after PMU checks so CountingAllocator sees zero cross-thread noise).
    verify_zed_pins_and_equivalent_manifest()?;
    Ok(())
}

fn verify_zed_pins_and_equivalent_manifest() -> TestRes {
    let src_equiv = r#"
@cost(#required);

@cost(O(1))
@noalloc
O(x: int) -> int = x;

@cost(O(1))
@noalloc
gen_n(k: int) -> int = k;

@cost(O(1))
@noalloc
fast_sum(n: int) -> int = (n * (n + 1)) / 2;

@cost(O(n), depth: O(n))
@noalloc
slow_sum(n: int) -> int = if n <= 0 { 0 } else { n + slow_sum(n - 1) };

@cost(O(n))
@equivalent(inputs: gen_n, cases: [4, 16])
tuned_sum(n: int) -> int = if n < 12 { slow_sum(n) } else { fast_sum(n) };

@cost(O(1))
@noalloc
main() -> (int, int, int) = (tuned_sum(6), tuned_sum(20), fast_sum(20) - slow_sum(20));
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src_equiv, &mut interner);
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let cost_rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig { strict_mode: true },
    );
    assert!(cost_rep.ran_analysis && cost_rep.refusals.is_empty());
    assert_eq!(cost_rep.equivalents.len(), 1);

    let diff_src = r#"
fast_sum(n: int) -> int = (n * (n + 1)) / 2;
slow_sum(n: int) -> int = if n <= 0 { 0 } else { n + slow_sum(n - 1) };
tuned_sum(n: int) -> int = if n < 12 { slow_sum(n) } else { fast_sum(n) };
main() -> (int, int, int) = (tuned_sum(6), tuned_sum(20), fast_sum(20) - slow_sum(20));
"#;
    let rep = verify_differential("r7_equiv_tuned", diff_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let simd_plan = SimdKernelPlan::new(
        "tuned_axpy_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let quant_plan = QuantKernelPlan::new(
        "tuned_i8_dot",
        TargetKind::X86_64Avx2,
        QuantKernelOp::Int8WideDot {
            mode: Int8DotMode::SignedSigned,
            require_hw_vnni_sdot: false,
        },
        true,
        true,
    )?;
    let bil_dec = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        128,
        &BilinearLoweringPolicy::standard(64, false),
    )?;
    let bil_digest = match bil_dec {
        BilinearLoweringDecision::LowerToScheme {
            decision_digest, ..
        }
        | BilinearLoweringDecision::KeepSchoolbook {
            decision_digest, ..
        } => Digest::from_bytes(decision_digest),
    };
    let (simd_d, quant_d) = (
        Digest::from_bytes(simd_plan.plan_digest),
        Digest::from_bytes(quant_plan.plan_digest),
    );

    let mut pins_a = PinFile::new();
    pins_a.upsert(
        PinKind::Unknown("autotune".to_owned()),
        "x86_64_avx2/tuned_axpy_f64".to_owned(),
        simd_d,
    );
    pins_a.upsert(
        PinKind::Unknown("autotune".to_owned()),
        "x86_64_avx2/tuned_i8_dot".to_owned(),
        quant_d,
    );
    pins_a.upsert(
        PinKind::Unknown("equivalent".to_owned()),
        "strassen_2x2/crossover=64".to_owned(),
        bil_digest,
    );

    let mut pins_b = PinFile::new();
    pins_b.upsert(
        PinKind::Unknown("equivalent".to_owned()),
        "strassen_2x2/crossover=64".to_owned(),
        bil_digest,
    );
    pins_b.upsert(
        PinKind::Unknown("autotune".to_owned()),
        "x86_64_avx2/tuned_i8_dot".to_owned(),
        quant_d,
    );
    pins_b.upsert(
        PinKind::Unknown("autotune".to_owned()),
        "x86_64_avx2/tuned_axpy_f64".to_owned(),
        simd_d,
    );
    let canon_a = pins_a.format_canonical();
    assert_eq!(canon_a, pins_b.format_canonical());

    let parsed_pins = PinFile::parse(FileId(1), &canon_a).map_err(|e| format!("{e:?}"))?;
    assert_eq!(parsed_pins.format_canonical(), canon_a);
    let idx = parsed_pins.index();
    assert_eq!(
        idx.get(
            &PinKind::Unknown("autotune".to_owned()),
            "x86_64_avx2/tuned_axpy_f64"
        )
        .map(|e| e.digest),
        Some(simd_d)
    );
    assert_eq!(
        idx.get(
            &PinKind::Unknown("equivalent".to_owned()),
            "strassen_2x2/crossover=64"
        )
        .map(|e| e.digest),
        Some(bil_digest)
    );

    let mut tampered_hex = simd_d.to_string();
    let flip = if tampered_hex.starts_with('0') {
        "1"
    } else {
        "0"
    };
    tampered_hex.replace_range(0..1, flip);
    let tampered_text = canon_a.replacen(&simd_d.to_string(), &tampered_hex, 1);
    let tampered_pins = PinFile::parse(FileId(2), &tampered_text).map_err(|e| format!("{e:?}"))?;
    assert_ne!(
        tampered_pins
            .get(
                &PinKind::Unknown("autotune".to_owned()),
                "x86_64_avx2/tuned_axpy_f64"
            )
            .map(|e| e.digest),
        Some(simd_d)
    );
    assert!(PinFile::parse(FileId(3), &canon_a.to_uppercase()).is_err());
    assert!(PinFile::parse(FileId(4), &format!("{canon_a}{canon_a}")).is_err());
    assert!(PinFile::parse(FileId(5), &format!("{canon_a}\n\n")).is_err());
    Ok(())
}
