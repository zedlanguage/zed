//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the compiled pure-Zed
//! MLIR/LLVM backend modules:
//! 1. `mlir_llvm.zed` — `O(N)` textual MLIR IR emission (`MustAllocate`).
//! 2. `mlir_llvm/llvm_text.zed` — `O(N)` textual LLVM IR emission (`MustAllocate`).
//! 3. `layout_gpu.zed` — `O(N)` hierarchical GF(2) GPU swizzle tiling (`MustAllocate`).
//! 4. `targets.zed` — `O(1)` exhaustive `TargetHooks` lookup (`ExpectZero`).
//! 5. `device_abi.zed` — `O(1)` `DeviceTypeEncoder` + `DLPack` lookup (`ExpectZero`).
//! 6. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        let src = fs::read_to_string(path)?;
        let unit =
            compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{rel}`");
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

struct BenchFixture {
    ctx: RtContext,
    arg: OwnedWord,
}

impl BenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for BenchFixture {
    fn drop(&mut self) {
        assert_eq!(self.ctx.heap.live_objects(), 0, "bench fixture heap leak");
    }
}

fn invoke_and_release(jit: &JitModule, sym: SymId, mut fx: BenchFixture) -> (u64, BenchFixture) {
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut fx.ctx, &refs);
    assert!(res.is_ok(), "JIT bench call failed");
    let tag = if let Ok(out) = res {
        let t = out.as_ref(&fx.ctx.heap).map_or(u64::MAX, |w| w.tag());
        assert!(fx.ctx.heap.release(out).is_ok(), "heap release failed");
        let live = fx.ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during PMU scaling");
        t ^ live
    } else {
        u64::MAX
    };
    (black_box(tag), fx)
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_mlir_llvm_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_linear_bench(
    unit: &CompiledUnitJit,
    fn_name: &str,
    label: &str,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = unit.sym(fn_name)?;
    let rep = check_scaling_fresh(label, 256, 5, BenchFixture::new, |fx| {
        invoke_and_release(&unit.jit, sym, fx)
    })?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &rep,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;
    Ok(rep)
}

fn run_o1_bench(unit: &CompiledUnitJit, fn_name: &str, label: &str) -> TestRes {
    let sym = unit.sym(fn_name)?;
    let rep = check_scaling_fresh(label, 1000, 5, BenchFixture::new, |fx| {
        invoke_and_release(&unit.jit, sym, fx)
    })?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&rep, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)
}

fn run_negative_controls(r_mlir: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "r9_mlir_neg_quadratic_64_to_512",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(N^2) control, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r9_mlir_neg_expect_zero_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation on ExpectZero negative control"
    );
    assert!(
        matches!(
            r_mlir.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded check to reject O(N) MLIR lowering"
    );
    Ok(())
}

#[test]
fn r9_mlir_llvm_pmu_scaling_and_negative_controls() -> TestRes {
    let mlir = CompiledUnitJit::compile("zed/backend/mlir_llvm.zed")?;
    let llvm = CompiledUnitJit::compile("zed/backend/mlir_llvm/llvm_text.zed")?;
    let lay = CompiledUnitJit::compile("zed/backend/mlir_llvm/layout_gpu.zed")?;
    let tgts = CompiledUnitJit::compile("zed/backend/mlir_llvm/targets.zed")?;
    let abi = CompiledUnitJit::compile("zed/backend/mlir_llvm/device_abi.zed")?;

    let r_mlir = run_linear_bench(
        &mlir,
        "mlir_bench_emit_text_linear",
        "r9_mlir_emit_text_linear_256_to_2048",
    )?;
    let _ = run_linear_bench(
        &llvm,
        "llvm_bench_emit_text_linear",
        "r9_llvm_emit_text_linear_256_to_2048",
    )?;
    let _ = run_linear_bench(
        &lay,
        "layout_gpu_bench_linear",
        "r9_layout_gpu_swizzle_256_to_2048",
    )?;
    run_o1_bench(
        &tgts,
        "targets_bench_o1_lookup",
        "r9_targets_hooks_o1_1000_to_8000",
    )?;
    run_o1_bench(
        &abi,
        "device_abi_bench_o1_lookup",
        "r9_device_abi_o1_1000_to_8000",
    )?;
    run_negative_controls(&r_mlir)
}
