#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification for the self-hosted
//! pure-Zed IR tree-shaker (`R9-04b/tree-shake-selfhost`):
//! 1. Linear `O(V + E)` full tree-shaking & dense compaction (`ts_tree_shake_module`)
//!    over `1x -> 8x` mixed live + dead cyclic graphs (`<= 9.0x`, `MustAllocate`).
//! 2. `O(1)` (`<= 1.5x`) sparse root-seeded live-cone reachability (`ts_trace_live_cone`)
//!    over a fixed 6-function live cone + `1x -> 8x` disconnected dead functions
//!    (proving the worklist touches strictly `O(V_live + E_live)`!).
//! 3. `O(1)` (`<= 1.5x`, `0 -> 0 B`, `ExpectZero`) `ts_remapped_func` / `ts_is_reachable`
//!    queries over `1x -> 8x` remap tables.
//! 4. All `3/3` negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

use std::cell::RefCell;
use std::error::Error;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_HARNESS_SUFFIX: &str = "main() -> int = 0;\n";

struct CompiledBenchJit {
    jit: JitModule,
    build_graph: SymId,
    build_roots: SymId,
    build_remap: SymId,
    run_full_shake: SymId,
    run_live_cone: SymId,
    query_remap_batch: SymId,
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_selfhost_bench_jit() -> Result<CompiledBenchJit, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/tree_shake.zed");
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &dot_pkg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = format!(
        "{}\n\n{BENCH_HARNESS_SUFFIX}",
        link_workspace_to_source(&ws)
    );
    let unit = compile_source_with_mode(
        "ts_bench_jit",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "bench JIT compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    Ok(CompiledBenchJit {
        jit,
        build_graph: sym("ts_build_scaled_graph")?,
        build_roots: sym("ts_root_roots_zero")?,
        build_remap: sym("ts_probe_build_remap")?,
        run_full_shake: sym("ts_probe_full_shake")?,
        run_live_cone: sym("ts_probe_live_cone")?,
        query_remap_batch: sym("ts_probe_query_remap_o1")?,
    })
}

struct ModuleFixture {
    ctx: RefCell<RtContext>,
    module_word: Option<OwnedWord>,
    roots_word: Option<OwnedWord>,
    expected: i64,
}

impl Drop for ModuleFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.module_word.take() {
            let _ = ctx.heap.release(w);
        }
        if let Some(w) = self.roots_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "ModuleFixture leaked RtHeap objects"
        );
    }
}

struct RemapFixture {
    ctx: RefCell<RtContext>,
    remap_word: Option<OwnedWord>,
    base_fid: OwnedWord,
}

impl Drop for RemapFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.remap_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "RemapFixture leaked RtHeap objects"
        );
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = jit.call_by_name_owned(sym, ctx, args) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    val
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_ir_tree_shake_selfhost_scaling] {}: metric={:?} work={:.2}x ({}->{}) \
         bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn scaling_selfhost_full_tree_shake_linear() -> TestRes {
    let bench = compile_selfhost_bench_jit()?;
    let rep = check_scaling(
        "r9_selfhost_full_tree_shake_linear",
        64,
        5,
        |half_n| {
            let mut ctx = RtContext::default();
            let half_w = OwnedWord::int(half_n as i64);
            let module_word = bench
                .jit
                .call_by_name_owned(bench.build_graph, &mut ctx, &[&half_w, &half_w])
                .ok();
            let roots_word = bench
                .jit
                .call_by_name_owned(bench.build_roots, &mut ctx, &[])
                .ok();
            assert!(module_word.is_some() && roots_word.is_some());
            ModuleFixture {
                ctx: RefCell::new(ctx),
                module_word,
                roots_word,
                expected: (half_n * 2) as i64,
            }
        },
        |fx| {
            if let (Some(mw), Some(rw)) = (fx.module_word.as_ref(), fx.roots_word.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(&bench.jit, bench.run_full_shake, &mut ctx, &[mw, rw]);
                assert_eq!(v, fx.expected);
                black_box(v);
            }
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "full tree-shake exceeded preferred {PREFERRED_RATIO:.1}x: {:.2}x",
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "full tree-shake bytes ratio exceeded preferred {PREFERRED_RATIO:.1}x: {:?}",
        rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn scaling_selfhost_sparse_live_cone_o1() -> TestRes {
    let bench = compile_selfhost_bench_jit()?;
    // Fixed 6-function live cone while disconnected dead functions scale 1x=1024 -> 8x=8192.
    let rep = check_scaling(
        "r9_selfhost_sparse_live_cone_o1",
        1024,
        5,
        |dead_n| {
            let mut ctx = RtContext::default();
            let live_w = OwnedWord::int(6);
            let dead_w = OwnedWord::int(dead_n as i64);
            let module_word = bench
                .jit
                .call_by_name_owned(bench.build_graph, &mut ctx, &[&live_w, &dead_w])
                .ok();
            let roots_word = bench
                .jit
                .call_by_name_owned(bench.build_roots, &mut ctx, &[])
                .ok();
            assert!(module_word.is_some() && roots_word.is_some());
            ModuleFixture {
                ctx: RefCell::new(ctx),
                module_word,
                roots_word,
                expected: 24,
            }
        },
        |fx| {
            if let (Some(mw), Some(rw)) = (fx.module_word.as_ref(), fx.roots_word.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(&bench.jit, bench.run_live_cone, &mut ctx, &[mw, rw]);
                assert_eq!(v, fx.expected);
                black_box(v);
            }
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= 1.5),
        "expected O(1) <= 1.5x live-cone bytes ratio, got {:?}",
        rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn scaling_selfhost_remap_query_o1_zero_alloc() -> TestRes {
    let bench = compile_selfhost_bench_jit()?;
    let rep = check_scaling(
        "r9_selfhost_remap_query_o1_zero_alloc",
        512,
        7,
        |half_n| {
            let mut ctx = RtContext::default();
            let half_w = OwnedWord::int(half_n as i64);
            let module_word = bench
                .jit
                .call_by_name_owned(bench.build_graph, &mut ctx, &[&half_w, &half_w])
                .ok();
            let remap_word = module_word.as_ref().and_then(|mw| {
                bench
                    .jit
                    .call_by_name_owned(bench.build_remap, &mut ctx, &[mw])
                    .ok()
            });
            if let Some(mw) = module_word {
                let _ = ctx.heap.release(mw);
            }
            assert!(remap_word.is_some());
            RemapFixture {
                ctx: RefCell::new(ctx),
                remap_word,
                base_fid: OwnedWord::int((half_n / 2) as i64),
            }
        },
        |fx| {
            if let Some(rw) = fx.remap_word.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let mut acc = 0i64;
                for _ in 0..16 {
                    let v = call_i64(
                        &bench.jit,
                        bench.query_remap_batch,
                        &mut ctx,
                        &[rw, &fx.base_fid],
                    );
                    assert!(v > 0);
                    acc = acc.wrapping_add(v);
                }
                black_box(acc);
            }
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_selfhost_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic `O(N^2)` work MUST fail `check_scaling` (`WorkLimitExceeded`).
    let quad = check_scaling(
        "neg_ctrl_selfhost_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Unexpected heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let leak = check_scaling(
        "neg_ctrl_selfhost_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear growth MUST fail `O(1)` (`Sublinear { max_ratio: 1.5 }`).
    let lin = check_scaling(
        "neg_ctrl_selfhost_linear_on_o1",
        512,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
