//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-02b/gpu-verify`:
//! 1. Ozaki II `INT8`/`FP8`/`FP6`/`FP4` table audit + error-bound verification batch (`MustAllocate`, `<= 9.0x`).
//! 2. `--debug-nan-origin` numerical pipeline provenance scan (`MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` disabled `--debug-nan-origin` bypass (`ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 4. `O(1)` pre-verified Ozaki II certificate digest lookup over `1,024 -> 8,192` table (`ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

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

const OZAKI_ERROR_BENCH_DRIVER: &str = r#"
gpu_bench_ozaki_and_error_batch(n: int) -> int =
    if n < 4 {
        -1
    } else {
        oz = loop {
            initial k = 0;
            initial .ok = true;
            initial .acc = 0;
            while k < n && ok;
            r3 = k mod 3;
            alpha = if r3 == 0 then 1 else if r3 == 1 then 2 else 4;
            step = match ozaki_cert_verify_builtin(1, alpha) {
                #targetBlocker -> -1,
                #invalidTableShape -> -2,
                #nonCoprimeModuli -> -3,
                #insufficientDynamicRange -> -4,
                #invalidGarnerInverse -> -5,
                #invalidBilinearCert -> -6,
                vc -> vc.modulus_count + vc.bilinear_rank,
            };
            ok' = step > 0;
            acc' = if step > 0 then acc + step else acc;
            k' = k + 1;
        };
        ea = audit_bench_error_bounds(n * 4);
        if oz.ok && ea > 0 then oz.acc + ea else -7
    };

gpu_bench_mk_f64_fx(n: int) -> ([f64], [int]) = {
    vs = loop {
        initial i = 0;
        initial cur = 0.5;
        initial .out: [f64] = [];
        while i < n;
        out' = out.push(cur);
        cur' = if cur >= 4.5 then 0.5 else cur + 0.25;
        i' = i + 1;
    }.out;
    offs = loop {
        initial i = 0;
        initial .out: [int] = [0];
        while i < n;
        nxt = i + 8;
        out' = out.push(if nxt < n then nxt else n);
        i' = nxt;
    }.out;
    (vs, offs)
};

gpu_bench_run_f64_fx(fx: ([f64], [int])) -> int =
    match gpu_verify_cross_device_f64_parity(fx[0], fx[1]) {
        #partitionDivergence -> -1,
        bits -> bits,
    };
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
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn compile_file(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        let src = fs::read_to_string(path)?;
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
        let rel = fx.ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        assert_eq!(
            fx.ctx.heap.live_objects(),
            0,
            "heap leak during PMU scaling"
        );
        v
    } else {
        -1
    };
    assert!(
        val > 0,
        "scaling driver returned non-positive sentinel `{val}`"
    );
    (black_box(val), fx)
}

struct PrebuiltCertTable {
    ctx: RtContext,
    table: Option<OwnedWord>,
    count: OwnedWord,
    live_before: u64,
}

impl PrebuiltCertTable {
    fn build(jit: &JitModule, build_sym: SymId, count: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let cap_word = OwnedWord::int((count * 2) as i64);
        let cnt_word = OwnedWord::int(count as i64);
        let refs = [&cap_word, &cnt_word];
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &refs);
        assert!(built.is_ok(), "ozaki_cert_table_build failed");
        let tbl = built.ok();
        let live_before = ctx.heap.live_objects();
        assert!(live_before > 0, "prebuilt cert table must hold heap arrays");
        Self {
            ctx,
            table: tbl,
            count: cnt_word,
            live_before,
        }
    }
}

impl Drop for PrebuiltCertTable {
    fn drop(&mut self) {
        if let Some(tbl) = self.table.take() {
            let rel = self.ctx.heap.release(tbl);
            assert!(rel.is_ok(), "prebuilt cert table release failed");
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "heap leak after O(1) cert table drop"
        );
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
        "[r9_gpu_verify_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_gpu_prebuilt_entry(
    jit: &JitModule,
    sym: SymId,
    with_count: bool,
    mut tbl: PrebuiltCertTable,
) -> (i64, PrebuiltCertTable) {
    let val = if let Some(ref handle) = tbl.table {
        let res = if with_count {
            jit.call_by_name_owned(sym, &mut tbl.ctx, &[handle, &tbl.count])
        } else {
            jit.call_by_name_owned(sym, &mut tbl.ctx, &[handle])
        };
        assert!(res.is_ok(), "prebuilt GPU scaling call failed");
        if let Ok(out) = res {
            let v = out
                .as_ref(&tbl.ctx.heap)
                .ok()
                .and_then(|w| w.as_int())
                .unwrap_or(-1);
            assert!(tbl.ctx.heap.release(out).is_ok(), "scalar release failed");
            assert_eq!(tbl.ctx.heap.live_objects(), tbl.live_before);
            v
        } else {
            -1
        }
    } else {
        -1
    };
    assert!(val > 0, "prebuilt GPU bench returned `{val}`");
    (black_box(val), tbl)
}

fn run_gpu_linear_benches(batch_jit: &CompiledUnitJit, nan_jit: &CompiledUnitJit) -> TestRes {
    let sym_batch = batch_jit.sym("gpu_bench_ozaki_and_error_batch")?;
    let r_batch = check_scaling_fresh(
        "r9_gpu_ozaki_tables_and_error_audit_16_to_128",
        16,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&batch_jit.jit, sym_batch, fx),
    )?;
    r_batch.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_batch,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let sym_mk_f64 = batch_jit.sym("gpu_bench_mk_f64_fx")?;
    let sym_run_f64 = batch_jit.sym("gpu_bench_run_f64_fx")?;
    let r_f64 = check_scaling_fresh(
        "r9_gpu_cross_device_f64_parity_128_to_1024",
        128,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(n as i64);
            let built = batch_jit
                .jit
                .call_by_name_owned(sym_mk_f64, &mut ctx, &[&arg]);
            assert!(built.is_ok(), "gpu_bench_mk_f64_fx failed");
            let live_before = ctx.heap.live_objects();
            PrebuiltCertTable {
                ctx,
                table: built.ok(),
                count: arg,
                live_before,
            }
        },
        |fx| run_gpu_prebuilt_entry(&batch_jit.jit, sym_run_f64, false, fx),
    )?;
    r_f64.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_f64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let sym_nan = nan_jit.sym("nan_bench_provenance_scan")?;
    let r_nan = check_scaling_fresh(
        "r9_gpu_nan_origin_provenance_scan_128_to_1024",
        128,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&nan_jit.jit, sym_nan, fx),
    )?;
    r_nan.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_nan,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )
}

fn run_gpu_o1_benches(nan_jit: &CompiledUnitJit, oz_jit: &CompiledUnitJit) -> TestRes {
    let sym_bypass = nan_jit.sym("nan_bench_disabled_bypass_o1")?;
    let r_bypass = check_scaling_fresh(
        "r9_gpu_nan_disabled_bypass_o1_1024_to_8192",
        1024,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&nan_jit.jit, sym_bypass, fx),
    )?;
    r_bypass.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_bypass, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    let sym_build = oz_jit.sym("ozaki_cert_table_build")?;
    let sym_probe = oz_jit.sym("ozaki_cert_bench_o1_lookup_tbl")?;
    let r_cert = check_scaling_fresh(
        "r9_gpu_ozaki_cert_digest_o1_1024_to_8192",
        1024,
        5,
        |n| PrebuiltCertTable::build(&oz_jit.jit, sym_build, n),
        |tbl| run_gpu_prebuilt_entry(&oz_jit.jit, sym_probe, true, tbl),
    )?;
    r_cert.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_cert, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)
}

fn run_gpu_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_gpu_neg_quadratic_64_to_512",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_gpu_neg_alloc_control_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_gpu_neg_sublinear_control_1024_to_8192",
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
fn r9_gpu_verify_pmu_scaling_and_negative_controls() -> TestRes {
    let oz_src = read_zed_file("zed/backend/gpu_verify/ozaki_cert.zed")?;
    let ea_src = read_zed_file("zed/backend/gpu_verify/error_audit.zed")?;
    let gv_src = read_zed_file("zed/backend/gpu_verify.zed")?;
    let batch_src = format!("{oz_src}\n{ea_src}\n{gv_src}\n{OZAKI_ERROR_BENCH_DRIVER}");
    let batch_jit = CompiledUnitJit::compile_src("gpu_verify_ozaki_error_batch.zed", &batch_src)?;
    let nan_jit = CompiledUnitJit::compile_file("zed/backend/gpu_verify/nan_provenance.zed")?;
    let oz_jit = CompiledUnitJit::compile_file("zed/backend/gpu_verify/ozaki_cert.zed")?;

    run_gpu_linear_benches(&batch_jit, &nan_jit)?;
    run_gpu_o1_benches(&nan_jit, &oz_jit)?;
    run_gpu_negative_controls()
}
