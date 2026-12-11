//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-02b` (`zed/backend/gpu_full/`):
//! 1. Streaming OCP `MXFP4` + `MXFP8` pack/unpack/dequantize (`16 -> 128` blocks, `MustAllocate`, `<= 9.0x`).
//! 2. Multi-block GEMM + double-buffering + bank-conflict + WMMA + SM occupancy planning (`32 -> 256`, `<= 9.0x`).
//! 3. Multi-block CUDA + Ozaki II CRT + Vulkan GLSL 450 kernel emission (`16 -> 128`, `MustAllocate`, `<= 9.0x`).
//! 4. `O(1)` DLPack v1.0 descriptor lookup (`1,024 -> 8,192`, `ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 5. `O(1)` quantization format descriptor lookup (`1,024 -> 8,192`, `ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 6. Negative controls (`black_box`) proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const EMIT_COMBINED_BENCH_DRIVER: &str = r#"
gpu_full_bench_emit_all_linear(n: int) -> int =
  cu_bench_emit_batch_linear(n)
    + cu_oz_bench_emit_linear(n)
    + spv_bench_emit_batch_linear(n);
"#;

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn compile_file(rel: &str) -> Result<Self, Box<dyn Error>> {
        let src = read_zed_file(rel)?;
        Self::compile_src(rel, &src)
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

struct ScalarBenchFixture {
    ctx: RtContext,
    arg: OwnedWord,
}

impl ScalarBenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for ScalarBenchFixture {
    fn drop(&mut self) {
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "heap leak in scalar bench fixture"
        );
    }
}

fn run_i64_entry(
    jit: &JitModule,
    sym: SymId,
    mut fx: ScalarBenchFixture,
) -> (i64, ScalarBenchFixture) {
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut fx.ctx, &refs);
    assert!(res.is_ok(), "JIT scaling call failed");
    let val = if let Ok(out) = res {
        let v = out
            .as_ref(&fx.ctx.heap)
            .ok()
            .and_then(|w| w.as_int())
            .unwrap_or(-1);
        assert!(fx.ctx.heap.release(out).is_ok(), "heap release failed");
        assert_eq!(
            fx.ctx.heap.live_objects(),
            0,
            "heap leak during PMU scaling"
        );
        v
    } else {
        -1
    };
    assert!(val > 0, "scaling driver returned non-positive `{val}`");
    (black_box(val), fx)
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_gpu_full_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_linear_benches(
    qm_jit: &CompiledUnitJit,
    ts_jit: &CompiledUnitJit,
    emit_jit: &CompiledUnitJit,
) -> TestRes {
    let sym_qm = qm_jit.sym("qm_bench_mxfp_pack_linear")?;
    let r_qm = check_scaling_fresh(
        "r9_gpu_full_mxfp_pack_unpack_16_to_128",
        16,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&qm_jit.jit, sym_qm, fx),
    )?;
    r_qm.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_qm,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let sym_ts = ts_jit.sym("ts_bench_plan_batch_linear")?;
    let r_ts = check_scaling_fresh(
        "r9_gpu_full_tile_plan_batch_32_to_256",
        32,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&ts_jit.jit, sym_ts, fx),
    )?;
    r_ts.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_ts,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let sym_em = emit_jit.sym("gpu_full_bench_emit_all_linear")?;
    let r_em = check_scaling_fresh(
        "r9_gpu_full_cuda_spirv_emit_16_to_128",
        16,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&emit_jit.jit, sym_em, fx),
    )?;
    r_em.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_em,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )
}

fn run_o1_benches(dlp_jit: &CompiledUnitJit, qf_jit: &CompiledUnitJit) -> TestRes {
    let sym_dlp = dlp_jit.sym("dlp_lookup_descriptor_o1")?;
    let r_dlp = check_scaling_fresh(
        "r9_gpu_full_dlpack_desc_lookup_o1_1024_to_8192",
        1024,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&dlp_jit.jit, sym_dlp, fx),
    )?;
    r_dlp.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_dlp, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    let sym_qf = qf_jit.sym("qf_desc_lookup_o1")?;
    let r_qf = check_scaling_fresh(
        "r9_gpu_full_quant_format_desc_o1_1024_to_8192",
        1024,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&qf_jit.jit, sym_qf, fx),
    )?;
    r_qf.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_qf, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)
}

fn run_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_gpu_full_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_gpu_full_neg_alloc_control_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(buf.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_gpu_full_neg_sublinear_control_1024_to_8192",
        1024,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_gpu_full_pmu_scaling_and_negative_controls() -> TestRes {
    let qm_jit = CompiledUnitJit::compile_file("zed/backend/gpu_full/quant_microscale.zed")?;
    let ts_jit = CompiledUnitJit::compile_file("zed/backend/gpu_full/tile_schedule.zed")?;
    let dlp_jit = CompiledUnitJit::compile_file("zed/backend/gpu_full/dlpack.zed")?;
    let qf_jit = CompiledUnitJit::compile_file("zed/backend/gpu_full/quant_formats.zed")?;

    let cu_src = read_zed_file("zed/backend/gpu_full/cuda_emit.zed")?;
    let oz_src = read_zed_file("zed/backend/gpu_full/cuda_ozaki_emit.zed")?;
    let spv_src = read_zed_file("zed/backend/gpu_full/spirv_emit.zed")?;
    let emit_src = format!("{cu_src}\n{oz_src}\n{spv_src}\n{EMIT_COMBINED_BENCH_DRIVER}");
    let emit_jit = CompiledUnitJit::compile_src("gpu_full_emit_combined.zed", &emit_src)?;
    let kv_jit = CompiledUnitJit::compile_file("zed/backend/gpu_full/kernel_verify.zed")?;

    run_linear_benches(&qm_jit, &ts_jit, &emit_jit)?;
    let sym_kv = kv_jit.sym("kv_bench_verify_spirv_linear")?;
    let r_kv = check_scaling_fresh(
        "r9_gpu_full_spirv_verify_256_to_2048",
        256,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&kv_jit.jit, sym_kv, fx),
    )?;
    r_kv.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_kv,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;
    run_o1_benches(&dlp_jit, &qf_jit)?;
    run_negative_controls()
}
