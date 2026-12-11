//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for Zed's Pure-Zed DataFrame
//! library (`R9-02c/dataframe`):
//!
//! 1. `filter + groupby.agg + inner/left merge` (`O(N)` radix / `O(N log N)` general, `MustAllocate`).
//! 2. `rolling(W=64)` sum + circular monotonic-deque min/max + `cumsum` (`O(N)`, `MustAllocate`).
//! 3. `read_tsv -> DataFrame -> to_matrix -> zscore + cov` (`O(N)`, `MustAllocate`).
//! 4. Open-addressed `O(1)` column-name lookup across `1,024 -> 8,192` columns
//!    (`ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 5. Three negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` are caught.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_file(name: &str, rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        let raw = fs::read_to_string(&path)?;
        let src = if raw.starts_with("import ") || raw.contains("\nimport ") {
            let pkg = PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            };
            let ws = load_workspace_from_file(&path, &pkg)?;
            assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
            link_workspace_to_source(&ws)
        } else {
            raw
        };
        let unit =
            compile_source_with_mode(name, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn invoke_linear_driver(jit: &JitModule, sym: SymId, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
    let refs = [arg];
    let res = jit.call_by_name_owned(sym, ctx, &refs);
    assert!(res.is_ok(), "JIT scaling driver call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(-1);
        assert!(val > 0, "scaling driver returned non-positive result {val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during linear scaling driver");
        black_box(val)
    } else {
        -1
    }
}

struct O1ColFixture {
    ctx: RtContext,
    index: Option<OwnedWord>,
    target: OwnedWord,
    expected_slot: i64,
    base_live: u64,
}

impl O1ColFixture {
    fn build(jit: &JitModule, build_sym: SymId, n_cols: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_arg = OwnedWord::int(n_cols as i64);
        let res = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_arg]);
        assert!(res.is_ok(), "fr_build_bench_index failed");
        let index = res.ok();
        let base_live = ctx.heap.live_objects();
        assert!(base_live > 0, "expected heap-allocated FrColIndex fixture");
        let mid = (n_cols / 2) as i64;
        Self {
            ctx,
            index,
            target: OwnedWord::int(mid),
            expected_slot: mid,
            base_live,
        }
    }
}

impl Drop for O1ColFixture {
    fn drop(&mut self) {
        if let Some(idx) = self.index.take() {
            let rel = self.ctx.heap.release(idx);
            assert!(rel.is_ok(), "failed to release FrColIndex fixture");
            assert_eq!(
                self.ctx.heap.live_objects(),
                0,
                "FrColIndex fixture leaked heap objects on drop"
            );
        }
    }
}

fn invoke_o1_lookup(
    jit: &JitModule,
    lookup_sym: SymId,
    mut fx: O1ColFixture,
) -> (i64, O1ColFixture) {
    let mut acc = 0i64;
    if let Some(idx_word) = fx.index.as_ref() {
        for _ in 0..256 {
            let refs = [idx_word, &fx.target];
            let res = jit.call_by_name_owned(lookup_sym, &mut fx.ctx, &refs);
            assert!(res.is_ok(), "fr_bench_lookup_o1 failed");
            if let Ok(out) = res {
                let slot = out
                    .as_ref(&fx.ctx.heap)
                    .ok()
                    .and_then(|w| w.as_word().as_int())
                    .unwrap_or(-1);
                assert_eq!(slot, fx.expected_slot, "O(1) column lookup mismatch");
                let rel = fx.ctx.heap.release(out);
                assert!(rel.is_ok(), "heap release failed");
                acc = acc.wrapping_add(slot);
            }
        }
    }
    assert_eq!(
        fx.ctx.heap.live_objects(),
        fx.base_live,
        "heap leak during O(1) column lookup"
    );
    (black_box(acc), fx)
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_dataframe_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn r9_dataframe_pmu_scaling_and_negative_controls() -> TestRes {
    let gj_jit = CompiledUnitJit::compile_file(
        "r9_df_gj_scaling.zed",
        "zed/lib/dataframe/groupby_join.zed",
    )?;
    let wr_jit = CompiledUnitJit::compile_file(
        "r9_df_wr_scaling.zed",
        "zed/lib/dataframe/window_reshape.zed",
    )?;
    let iot_jit =
        CompiledUnitJit::compile_file("r9_df_iot_scaling.zed", "zed/lib/dataframe/io_tensor.zed")?;
    let fr_jit =
        CompiledUnitJit::compile_file("r9_df_fr_scaling.zed", "zed/lib/dataframe/frame.zed")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. filter + groupby.agg + inner/left merge pipeline (`MustAllocate`, strictly <= 9.0x).
    let sym_pipe = gj_jit.sym("gj_bench_pipeline")?;
    let r_pipe = check_scaling(
        "r9_df_filter_groupby_merge_256_to_2048",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_linear_driver(&gj_jit.jit, sym_pipe, &mut ctx, arg),
    )?;
    r_pipe.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_pipe,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Strictly O(N) sliding rolling(W=64) sum + circular deque min/max + cumsum (`MustAllocate`, <= 9.0x).
    let sym_roll = wr_jit.sym("wr_bench_rolling_64")?;
    let r_roll = check_scaling(
        "r9_df_rolling64_deque_cumsum_512_to_4096",
        512,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_linear_driver(&wr_jit.jit, sym_roll, &mut ctx, arg),
    )?;
    r_roll.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_roll,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. Strictly O(N) read_tsv -> DataFrame -> to_matrix -> zscore + cov (`MustAllocate`, <= 9.0x).
    let sym_iot = iot_jit.sym("iot_bench_tsv_matrix_cov")?;
    let r_iot = check_scaling(
        "r9_df_tsv_matrix_zscore_cov_128_to_1024",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_linear_driver(&iot_jit.jit, sym_iot, &mut ctx, arg),
    )?;
    r_iot.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_iot,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Zero-alloc O(1) open-addressed column-name lookup across 1,024 -> 8,192 columns (`ExpectZero`).
    let sym_build = fr_jit.sym("fr_build_bench_index")?;
    let sym_lookup = fr_jit.sym("fr_bench_lookup_o1")?;
    let r_o1 = check_scaling_fresh(
        "r9_df_o1_col_lookup_1024_to_8192",
        1_024,
        3,
        |n| O1ColFixture::build(&fr_jit.jit, sym_build, n),
        |fx| invoke_o1_lookup(&fr_jit.jit, sym_lookup, fx),
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 5. Three negative controls: quadratic work, unexpected allocation, and sublinear cap violation.
    let quad_err = check_scaling(
        "r9_df_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!("[r9_dataframe_scaling] neg_ctrl_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_pipe.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating groupby/join pipeline must fail ExpectZero"
    );
    assert!(
        matches!(
            r_roll.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear rolling workload must fail Sublinear(2.0)"
    );
    Ok(())
}
