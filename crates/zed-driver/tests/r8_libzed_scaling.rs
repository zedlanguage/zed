//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R8-00/libzed-verify`:
//!
//! Compiles real `libzed` bootstrap modules (`ds`, `graph`, `diag`, `hash`,
//! `text`, `parallel`) via Cranelift JIT (`OptLevel::Speed`, proof opts enabled)
//! ONCE outside the timed windows and measures steady-state native JIT execution:
//!
//! 1. `O(N)` `libzed::ds` (`UnionFind` chain union + 8-bit LSD `radix_sort_nonneg`):
//!    `MustAllocate`, `<= 9.0x` preferred (`< 10.5x` hard cap).
//! 2. `O(V + E)` `libzed::graph` + `libzed::parallel` (CSR `digraph_from_edges`,
//!    cyclic 2-cycle `tarjan_scc` + `bourdoncle_wto`, diamond-DAG `schedule_dag_waves`):
//!    `MustAllocate`, `<= 9.0x` preferred.
//! 3. `O(K + E)` `libzed::diag` (`build_fix_plan` 2-pass stable radix-sorted
//!    per-file edit conflict sweep over pre-built `DiagBag` with 25% same-file overlaps):
//!    `MustAllocate`, `<= 9.0x` preferred.
//! 4. `O(N)` `libzed::hash` + `libzed::text` (`blake3_u8` + `line_index_build`):
//!    `MustAllocate`, `<= 9.0x` preferred.
//! 5. `O(1)` `libzed::ds` (`bitset_test` over pre-built `N`-bit `BitSet` fixture):
//!    `BytesExpectation::ExpectZero` (`0 -> 0 B`), `<= 1.5x`.
//! 6. `O(log N)` `libzed::text` (`line_index_line_at` binary search over
//!    pre-built `N`-line `LineIndex`): `BytesExpectation::ExpectZero`
//!    (`0 -> 0 B`), `<= 2.0x`.
//! 7. Negative controls proving `WorkLimitExceeded` (quadratic workload) and
//!    `UnexpectedAllocation` (`ExpectZero` violation) fire deterministically.
//!
//! Locates `libzed` via `ZED_LIBZED_DIR` or sibling `../libzed` relative to the
//! repository root (zero hardcoded user-directory paths).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{PackageConfig, compile_workspace_file};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CompiledLibzedJit {
    jit: JitModule,
    fn_ds_linear: SymId,
    fn_graph_linear: SymId,
    fn_build_fix_fixture: SymId,
    fn_run_fix_plan: SymId,
    fn_hash_text_linear: SymId,
    fn_build_o1_fixture: SymId,
    fn_query_o1: SymId,
    fn_build_lines_fixture: SymId,
    fn_query_line_ologn: SymId,
}

struct RtLinearFixture {
    ctx: RtContext,
    arg_n: OwnedWord,
    last_out: OwnedWord,
}

impl Drop for RtLinearFixture {
    fn drop(&mut self) {
        let out = std::mem::replace(&mut self.last_out, OwnedWord::unit());
        let _ = self.ctx.heap.release(out);
        let arg = std::mem::replace(&mut self.arg_n, OwnedWord::unit());
        let _ = self.ctx.heap.release(arg);
        debug_assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

struct RtQueryFixture {
    ctx: RtContext,
    structure: OwnedWord,
    arg_n: OwnedWord,
}

impl Drop for RtQueryFixture {
    fn drop(&mut self) {
        let st = std::mem::replace(&mut self.structure, OwnedWord::unit());
        let _ = self.ctx.heap.release(st);
        let arg = std::mem::replace(&mut self.arg_n, OwnedWord::unit());
        let _ = self.ctx.heap.release(arg);
        debug_assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err(
        "libzed root not found: set ZED_LIBZED_DIR or check out `libzed/` beside the workspace"
            .into(),
    )
}

fn compile_libzed_bench_jit() -> Result<CompiledLibzedJit, Box<dyn Error>> {
    let root = discover_libzed_root()?;
    let cw = compile_workspace_file(
        &root.join("tests/bench_drivers.zed"),
        PackageConfig::default(),
    )?;
    assert!(
        !cw.has_errors(),
        "compile errors in libzed/tests/bench_drivers.zed:\n{}",
        cw.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let compiled = cw.require_compiled()?;
    let residual = compiled.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &residual.residual_module,
        &residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let resolve_sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        compiled
            .interner
            .get(name)
            .ok_or_else(|| format!("missing benchmark symbol `{name}`").into())
    };
    Ok(CompiledLibzedJit {
        jit,
        fn_ds_linear: resolve_sym("bench_ds_linear")?,
        fn_graph_linear: resolve_sym("bench_graph_linear")?,
        fn_build_fix_fixture: resolve_sym("bench_build_fix_plan_fixture")?,
        fn_run_fix_plan: resolve_sym("bench_run_fix_plan")?,
        fn_hash_text_linear: resolve_sym("bench_hash_text_linear")?,
        fn_build_o1_fixture: resolve_sym("bench_build_o1_fixture")?,
        fn_query_o1: resolve_sym("bench_query_o1")?,
        fn_build_lines_fixture: resolve_sym("bench_build_lines_fixture")?,
        fn_query_line_ologn: resolve_sym("bench_query_line_ologn")?,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r8_libzed_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
}

fn verify_linear_call_ok(jit: &JitModule, sym: SymId, n: usize) -> BenchRes {
    let mut ctx = RtContext::default();
    let arg_n = OwnedWord::int(i64::try_from(n)?);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg_n])?;
    let val = out.as_raw_word().as_int().ok_or("expected int return")?;
    assert!(val != -1, "unexpected sentinel return for n={n}");
    ctx.heap.release(out)?;
    ctx.heap.release(arg_n)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after linear call");
    Ok(())
}

fn verify_query_call_ok(jit: &JitModule, build_sym: SymId, query_sym: SymId, n: usize) -> BenchRes {
    let mut ctx = RtContext::default();
    let arg_n = OwnedWord::int(i64::try_from(n)?);
    let structure = jit.call_by_name_owned(build_sym, &mut ctx, &[&arg_n])?;
    let out = jit.call_by_name_owned(query_sym, &mut ctx, &[&structure, &arg_n])?;
    let val = out.as_raw_word().as_int().ok_or("expected int return")?;
    assert!(val > 0, "query benchmark returned non-positive {val}");
    ctx.heap.release(out)?;
    ctx.heap.release(structure)?;
    ctx.heap.release(arg_n)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after query call");
    Ok(())
}

fn run_linear_jit_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    base_n: usize,
) -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        name,
        base_n,
        3,
        |n| RtLinearFixture {
            ctx: RtContext::default(),
            arg_n: OwnedWord::int(i64::try_from(n).unwrap_or(0)),
            last_out: OwnedWord::unit(),
        },
        |mut fix| {
            let arg = black_box(&fix.arg_n);
            let out = jit
                .call_by_name_owned(sym, &mut fix.ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let val = out.as_raw_word().as_int().unwrap_or(-1);
            fix.last_out = out;
            black_box(val)
        },
    )
}

fn run_query_jit_bench(
    name: &'static str,
    jit: &JitModule,
    build_sym: SymId,
    query_sym: SymId,
    base_n: usize,
) -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        name,
        base_n,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let arg_n = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let structure = jit
                .call_by_name_owned(build_sym, &mut ctx, &[&arg_n])
                .unwrap_or_else(|_| OwnedWord::unit());
            RtQueryFixture {
                ctx,
                structure,
                arg_n,
            }
        },
        |mut fix| {
            let out = jit
                .call_by_name_owned(
                    query_sym,
                    &mut fix.ctx,
                    &[black_box(&fix.structure), black_box(&fix.arg_n)],
                )
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let v = out.as_raw_word().as_int().unwrap_or(-1);
            let _ = fix.ctx.heap.release(out);
            black_box(v)
        },
    )
}

#[test]
fn r8_libzed_linear_ds_graph_hash_text_pmu_scaling() -> BenchRes {
    let compiled = compile_libzed_bench_jit()?;
    verify_linear_call_ok(&compiled.jit, compiled.fn_ds_linear, 256)?;
    verify_linear_call_ok(&compiled.jit, compiled.fn_graph_linear, 96)?;
    verify_query_call_ok(
        &compiled.jit,
        compiled.fn_build_fix_fixture,
        compiled.fn_run_fix_plan,
        128,
    )?;
    verify_linear_call_ok(&compiled.jit, compiled.fn_hash_text_linear, 256)?;

    let ds_rep = run_linear_jit_bench(
        "r8_libzed_ds_radix_and_bitset_1x_8x",
        &compiled.jit,
        compiled.fn_ds_linear,
        256,
    )?;
    assert_linear(&ds_rep)?;

    let graph_rep = run_linear_jit_bench(
        "r8_libzed_graph_csr_scc_waves_1x_8x",
        &compiled.jit,
        compiled.fn_graph_linear,
        96,
    )?;
    assert_linear(&graph_rep)?;

    let fix_rep = run_query_jit_bench(
        "r8_libzed_diag_radix_fix_plan_1x_8x",
        &compiled.jit,
        compiled.fn_build_fix_fixture,
        compiled.fn_run_fix_plan,
        128,
    )?;
    assert_linear(&fix_rep)?;

    let hash_rep = run_linear_jit_bench(
        "r8_libzed_hash_blake3_and_text_1x_8x",
        &compiled.jit,
        compiled.fn_hash_text_linear,
        256,
    )?;
    assert_linear(&hash_rep)?;
    Ok(())
}

#[test]
fn r8_libzed_o1_and_ologn_expect_zero_pmu_scaling() -> BenchRes {
    let compiled = compile_libzed_bench_jit()?;
    verify_query_call_ok(
        &compiled.jit,
        compiled.fn_build_o1_fixture,
        compiled.fn_query_o1,
        256,
    )?;
    verify_query_call_ok(
        &compiled.jit,
        compiled.fn_build_lines_fixture,
        compiled.fn_query_line_ologn,
        256,
    )?;

    // 1. O(1) BitSet point-test query over 256 -> 2048 elements (`ExpectZero`, `<= 1.5x`).
    let o1_rep = run_query_jit_bench(
        "r8_libzed_bitset_test_o1_expect_zero",
        &compiled.jit,
        compiled.fn_build_o1_fixture,
        compiled.fn_query_o1,
        256,
    )?;
    log_report(&o1_rep);
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. O(log N) binary-search line-index lookup over 256 -> 2048 lines (`ExpectZero`, `<= 2.0x`).
    let log_rep = run_query_jit_bench(
        "r8_libzed_line_index_binary_search_ologn_expect_zero",
        &compiled.jit,
        compiled.fn_build_lines_fixture,
        compiled.fn_query_line_ologn,
        256,
    )?;
    log_report(&log_rep);
    log_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    log_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    Ok(())
}

#[test]
fn r8_libzed_scaling_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic O(N^2) workload MUST trip `BenchError::WorkLimitExceeded`.
    let quad_err = check_scaling(
        "r8_libzed_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            let lim = black_box(n) as u64;
            for i in 0..lim {
                for j in 0..lim {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j) ^ 0x5a5a));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );

    // 2. Allocating closure MUST trip `BenchError::UnexpectedAllocation` under `ExpectZero`.
    let alloc_rep = check_scaling(
        "r8_libzed_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating negative control must fail with UnexpectedAllocation, got {alloc_err:?}"
    );

    // 3. Linear workload MUST trip `SublinearLimitExceeded` under `Sublinear { max_ratio: 2.0 }`.
    let lin_rep = check_scaling(
        "r8_libzed_neg_sublinear_breach",
        2048,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) as u64 {
                acc = acc.wrapping_add(black_box(i.wrapping_mul(31) ^ 0x9e37));
            }
            black_box(acc)
        },
    )?;
    let sub_err = lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 });
    assert!(
        matches!(sub_err, Err(BenchError::SublinearLimitExceeded { .. })),
        "linear workload must fail Sublinear check, got {sub_err:?}"
    );

    // 4. Constant zero-alloc workload MUST trip `WorkBelowMinimum` under `Linear` and fail `MustAllocate`.
    let const_rep = check_scaling(
        "r8_libzed_neg_const_and_zero_alloc",
        256,
        3,
        |n| n,
        |&_n| {
            let mut acc = 1u64;
            for i in 0..1024u64 {
                acc = acc.wrapping_add(black_box(i ^ 0x55));
            }
            black_box(acc)
        },
    )?;
    let min_err = const_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 });
    assert!(
        matches!(min_err, Err(BenchError::WorkBelowMinimum { .. })),
        "constant workload must fail Linear min_ratio, got {min_err:?}"
    );
    assert!(
        const_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "zero-alloc workload must fail MustAllocate"
    );
    Ok(())
}
