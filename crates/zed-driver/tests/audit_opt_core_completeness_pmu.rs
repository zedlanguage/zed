//! Core-0 hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`),
//! fail-closed negative controls (`neg_super`, `neg_sub` with LCG, `neg_alloc`),
//! and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`) for `zed-opt` core passes (SROA, LICM, const-fold,
//! gamma/theta refinement, and RC specialization).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, RunConfig, compile_source,
    run_jit, verify_differential,
};
use zed_opt::fold_constants;
use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[audit_opt_core_completeness_pmu] {} ({:?}): work={:.2}x ({} -> {}), \
         bytes={:?} ({} -> {})",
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
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn build_const_fold_chain(n: usize) -> ZirGraph {
    let mut nodes = Vec::with_capacity(n + 2);
    nodes.push(ZirNode {
        op: ZirOp::ConstI64(3),
        inputs: Vec::new(),
    });
    nodes.push(ZirNode {
        op: ZirOp::ConstI64(1),
        inputs: Vec::new(),
    });
    for i in 0..n {
        let prev = NodeId((i + 1) as u32);
        let op = match i % 3 {
            0 => ZirOp::AddI64,
            1 => ZirOp::SubI64,
            _ => ZirOp::AddI64,
        };
        nodes.push(ZirNode {
            op,
            inputs: vec![prev, NodeId(0)],
        });
    }
    let result = Some(NodeId((nodes.len() - 1) as u32));
    ZirGraph {
        regions: vec![ZirRegion { nodes, result }],
    }
}

fn gen_opt_core_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 180 + 128);
    s.push_str("type Pair = { a: int, b: int };\n");
    for i in 0..n {
        let _ = writeln!(
            s,
            "opt_fn_{i}(k: int) -> int = {{\n\
             \tp: Pair = {{ a: k + {i}, b: (10 + 20) * 2 }};\n\
             \tloop {{\n\
             \t\tinitial .i = 0;\n\
             \t\tinitial .acc = p.a;\n\
             \t\twhile i < 4;\n\
             \t\thoist_v = p.b + 7;\n\
             \t\tacc' = acc + hoist_v;\n\
             \t\ti' = i + 1;\n\
             \t}}.acc\n\
             }};"
        );
    }
    s.push_str("main() -> int = opt_fn_0(5);\n");
    s
}

fn gen_runtime_sroa_licm_source(iters: usize) -> String {
    format!(
        "type Acc = {{ x: int, y: int }};\n\
         step(p: Acc, c: int) -> Acc = {{ x: p.x + c, y: p.y + 1 }};\n\
         main() -> int = {{\n\
         \tbase = (12 + 8) * 3;\n\
         \tres = loop {{\n\
         \t\tinitial .i = 0;\n\
         \t\tinitial .st = {{ x: 0, y: 0 }};\n\
         \t\twhile i < {iters};\n\
         \t\thoist_v = base + 5;\n\
         \t\tst' = step(st, hoist_v);\n\
         \t\ti' = i + 1;\n\
         \t}}.st;\n\
         \tres.x + res.y\n\
         }};\n"
    )
}

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] {tag}: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep)
}

#[test]
fn core0_pmu_opt_core_scaling_and_negative_controls() -> TestRes {
    // 1. Direct `zed_opt::fold_constants` O(n) scaling (MustAllocate).
    let r_fold = check_scaling_allocating(
        "opt_core_fold_constants_linear",
        256,
        3,
        build_const_fold_chain,
        |graph| {
            let folded = fold_constants(black_box(graph));
            let n = folded.map_or(0, |(g, _)| g.regions[0].nodes.len());
            let _ = black_box(n);
        },
    )?;
    assert_scaling(
        &r_fold,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. Compile-time O(n) scaling across SROA + LICM + const-fold + gamma/theta passes.
    let r_compile = check_scaling_allocating(
        "opt_core_compile_sroa_licm_linear",
        8,
        3,
        gen_opt_core_module,
        |src| {
            let unit = compile_source("opt_core.zed", black_box(src), CompileConfig::default())
                .expect("opt_core module must compile");
            let nodes = unit.residual().map_or(0, |r| r.residual_module.nodes.len());
            let _ = black_box(nodes);
        },
    )?;
    assert_scaling(
        &r_compile,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. Runtime O(n) scaling of compiled SROA + LICM loop (compile in setup, run in body).
    let r_run = check_scaling_allocating(
        "opt_core_jit_run_sroa_licm_linear",
        256,
        3,
        |n| {
            let src = gen_runtime_sroa_licm_source(n);
            compile_source("opt_run.zed", &src, CompileConfig::default())
        },
        |compiled| {
            let unit = compiled.as_ref().expect("opt_run module must compile");
            let out = run_jit(black_box(unit), &RunConfig::default(), None)
                .expect("opt_run must execute");
            let _ = black_box(out.canonical.len());
        },
    )?;
    assert_scaling(
        &r_run,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. Negative control #1 (`neg_super`): O(n^2) workload MUST fail with WorkLimitExceeded.
    let neg_super = check_scaling(
        "opt_core_neg_super_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_super must fail with WorkLimitExceeded, got {neg_super:?}"
    );

    // 5. Negative control #2 (`neg_sub` with LCG): O(n) LCG loop MUST fail Sublinear { 1.5 }.
    let neg_sub = check_scaling(
        "opt_core_neg_sub_lcg",
        128,
        5,
        |n| n,
        |&n| {
            let mut state = 0x9e37_79b9_7f4a_7c15u64;
            for _ in 0..n {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            let _ = black_box(state);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "neg_sub must fail SublinearLimitExceeded, got {:?}",
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
    );

    // 6. Negative control #3 (`neg_alloc`): allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling_allocating(
        "opt_core_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![7u8; n * 64];
            keep(&buf);
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc must fail UnexpectedAllocation, got {:?}",
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero)
    );

    Ok(())
}

#[test]
fn opt_core_4way_differential_parity() -> TestRes {
    let src_sroa_licm = r#"
type Pair = { a: int, b: int };

make_pair(x: int) -> Pair = { a: x + 1, b: x * 2 };

main() -> int = {
    seed = make_pair(10);
    res = loop {
        initial .i = 0;
        initial .st = seed;
        while i < 8;
        hoist_v = (3 + 4) * 2;
        st' = { a: st.a + hoist_v, b: st.b + 1 };
        i' = i + 1;
    }.st;
    res.a + res.b
};
"#;
    assert_4way("opt_core_sroa_licm_4way", src_sroa_licm, "int:151")?;

    let src_gamma_const = r#"
classify(n: int) -> (int, int) =
    if n > 5 { (n * 2, (10 + 5) * 3) } else { (n + 1, 0) };

main() -> int = {
    (p0, p1) = classify(8);
    (q0, q1) = classify(2);
    p0 + p1 + q0 + q1
};
"#;
    assert_4way("opt_core_gamma_const_4way", src_gamma_const, "int:64")?;

    Ok(())
}
