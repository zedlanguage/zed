//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the compiled pure-Zed
//! `R9-02b/mlir-llvm` backend modules:
//! 1. `mlir_llvm.zed` — `O(N)` MLIR/LLVM lowering & validation (`MustAllocate`).
//! 2. `layout_gpu.zed` — `O(N)` hierarchical GF(2) GPU swizzle tiling (`MustAllocate`).
//! 3. `targets.zed` — `O(1)` exhaustive `TargetHooks` lookup (`ExpectZero`).
//! 4. `device_abi.zed` — `O(1)` `DeviceTypeEncoder` + `DLPack` lookup (`ExpectZero`).
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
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
        let unit = compile_source(rel, &src, CompileConfig::default())?;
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
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl BenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn invoke_and_release(jit: &JitModule, sym: SymId, fx: &BenchFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT bench call failed");
    if let Ok(out) = res {
        let tag = out.as_ref(&ctx.heap).map_or(u64::MAX, |w| w.tag());
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during PMU scaling");
        black_box(tag ^ live)
    } else {
        u64::MAX
    }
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

#[test]
fn r9_mlir_llvm_pmu_scaling_and_negative_controls() -> TestRes {
    let mlir = CompiledUnitJit::compile("zed/backend/mlir_llvm.zed")?;
    let lay = CompiledUnitJit::compile("zed/backend/mlir_llvm/layout_gpu.zed")?;
    let tgts = CompiledUnitJit::compile("zed/backend/mlir_llvm/targets.zed")?;
    let abi = CompiledUnitJit::compile("zed/backend/mlir_llvm/device_abi.zed")?;

    // 1. O(N) real textual MLIR IR emission via balanced rope join (`MustAllocate`, 256 -> 2048).
    let sym_mlir = mlir.sym("mlir_bench_emit_text_linear")?;
    let r_mlir = check_scaling(
        "r9_mlir_emit_text_linear_256_to_2048",
        256,
        5,
        BenchFixture::new,
        |fx| invoke_and_release(&mlir.jit, sym_mlir, fx),
    )?;
    r_mlir.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_mlir,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 2. O(N) hierarchical GF(2) GPU swizzle tile batch (`MustAllocate`, 256 -> 2048).
    let sym_lay = lay.sym("layout_gpu_bench_linear")?;
    let r_lay = check_scaling(
        "r9_layout_gpu_swizzle_256_to_2048",
        256,
        5,
        BenchFixture::new,
        |fx| invoke_and_release(&lay.jit, sym_lay, fx),
    )?;
    r_lay.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_lay,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 3. O(1) exhaustive TargetHooks lookup (`ExpectZero`, 1000 -> 8000).
    let sym_tgts = tgts.sym("targets_bench_o1_lookup")?;
    let r_tgts = check_scaling(
        "r9_targets_hooks_o1_1000_to_8000",
        1000,
        5,
        BenchFixture::new,
        |fx| invoke_and_release(&tgts.jit, sym_tgts, fx),
    )?;
    r_tgts.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_tgts, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. O(1) DeviceTypeEncoder + DLPack lookup (`ExpectZero`, 1000 -> 8000).
    let sym_abi = abi.sym("device_abi_bench_o1_lookup")?;
    let r_abi = check_scaling(
        "r9_device_abi_o1_1000_to_8000",
        1000,
        5,
        BenchFixture::new,
        |fx| invoke_and_release(&abi.jit, sym_abi, fx),
    )?;
    r_abi.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_abi, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 5. Negative controls: quadratic -> WorkLimitExceeded; allocating -> UnexpectedAllocation.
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
