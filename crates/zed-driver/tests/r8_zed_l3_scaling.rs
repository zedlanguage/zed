//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R8-01/zed-l3` self-hosted Layer-3 compiler modules:
//! 1. Compiled `zed/compiler/stage.zed` (`CompileDag` + `peDirty` + Tarjan
//!    Wait-SCC + BTA + memoized `mix`, `N = 128 -> 1024`).
//! 2. Compiled `zed/compiler/opt.zed` (flat-arena e-graph + union-find +
//!    saturation + Knuth-Dijkstra extraction + builder fusion, `N = 32 -> 256`,
//!    `128 -> 1024` e-nodes).
//! 3. Compiled `zed/compiler/verify.zed` (`TraceOrderCert` Tiers 1-3 +
//!    hyperplane + scoped `Delta(C) > 0` + 3-opcode Farkas + e-graph cert
//!    replay, `N = 64 -> 512`).
//! 4. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::Interner;
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_zir::{apply_alias_facts, plan_module_rc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn read_l3_module(name: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/compiler")
        .join(name);
    Ok(fs::read_to_string(&path)?)
}

fn compile_opt_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-r8-l3-sc-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("stage"))?;
    fs::create_dir_all(dir.join("verify"))?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(dir.join("stage/mix.zed"), read_l3_module("stage/mix.zed")?)?;
    fs::write(
        dir.join("verify/certs.zed"),
        read_l3_module("verify/certs.zed")?,
    )?;
    let entry = dir.join("entry.zed");
    fs::write(&entry, src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let mut interner = Interner::new();
    let cfg = CheckConfig {
        dot_assign: true,
        ..CheckConfig::default()
    };
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, cfg);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let opt = optimize_module(&elab.module, &interner, &PipelineOptConfig::default())?;
    let mut module = opt.module;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    let atoms = AtomTable::from_interner(&mut interner);
    Ok(JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?)
}

fn log_and_assert_linear(rep: &ScalingReport) -> TestRes {
    println!(
        "[r8_zed_l3_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                rep.name,
                br
            );
        }
    }
    Ok(())
}

fn run_compiled_l3_scaling(
    bench_name: &str,
    file: &str,
    entry_fn: &str,
    small_n: usize,
) -> TestRes {
    let base = read_l3_module(file)?;
    let large_n = small_n * 8;
    let jit_small = compile_opt_jit(&format!("{base}\nmain() -> int = {entry_fn}({small_n});\n"))?;
    let jit_large = compile_opt_jit(&format!("{base}\nmain() -> int = {entry_fn}({large_n});\n"))?;
    let rep = check_scaling_fresh(
        bench_name,
        small_n,
        5,
        |n| {
            let jit = if n == small_n { &jit_small } else { &jit_large };
            (jit, RtContext::new(DEFAULT_STACK_LIMIT))
        },
        |(jit, mut rt)| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "{bench_name} JIT call failed: {:?}", w.err());
            assert_eq!(rt.heap.live_objects(), 0, "{bench_name} leaked objects");
            (rt, black_box(w))
        },
    )?;
    log_and_assert_linear(&rep)
}

#[test]
fn r8_zed_l3_stage_compiled_pmu_scaling() -> TestRes {
    run_compiled_l3_scaling(
        "r8_zed_l3_stage_compiled_128_to_1024",
        "stage.zed",
        "stage_bench_pipeline",
        128,
    )
}

#[test]
fn r8_zed_l3_opt_compiled_pmu_scaling() -> TestRes {
    run_compiled_l3_scaling(
        "r8_zed_l3_opt_compiled_32_to_256",
        "opt.zed",
        "opt_bench_pipeline",
        32,
    )
}

#[test]
fn r8_zed_l3_verify_compiled_pmu_scaling() -> TestRes {
    run_compiled_l3_scaling(
        "r8_zed_l3_verify_compiled_64_to_512",
        "verify.zed",
        "verify_bench_pipeline",
        64,
    )
}

#[test]
fn r8_zed_l3_negative_controls_reject_quadratic_and_unexpected_alloc() -> TestRes {
    let quad_res = check_scaling(
        "r8_zed_l3_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(N^2) control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "r8_zed_l3_neg_expect_zero_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {alloc_err:?}"
    );
    Ok(())
}
