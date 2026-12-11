#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R9-02b/approx-quant`:
//! 1. Compiled `zed/backend/approx_quant/microscale.zed` streaming `MXFP4` +
//!    `MXFP6_E2M3` + `NVFP4` block quantize/dequantize (`N = 32 -> 256`,
//!    linear `MustAllocate`, `<= 9.0x`).
//! 2. Compiled `zed/backend/approx_quant/ozaki_ii.zed` 16-modulus INT8 CRT
//!    slice + dot + Garner reconstruction (`N = 64 -> 512`, linear
//!    `MustAllocate`, `<= 9.0x`).
//! 3. Compiled `zed/backend/approx_quant/formats.zed` `O(1)` format descriptor
//!    and policy lookup (`N = 100 -> 800`, `ExpectZero`, `<= 1.5x`).
//! 4. Compiled `zed/backend/approx_quant/fast_math.zed` `O(1)` `@approx` budget
//!    and `@cryptosafe` admission check (`N = 100 -> 800`, `ExpectZero`, `<= 1.5x`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded`.

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_zir::{apply_alias_facts, plan_module_rc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn read_approx_quant_module(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/backend")
        .join(rel);
    Ok(fs::read_to_string(&path)?)
}

fn compile_opt_jit(src: &str, entry_name: &str) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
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
    let sym = interner
        .get(entry_name)
        .ok_or_else(|| format!("missing entry symbol `{entry_name}`"))?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_approx_quant_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn run_compiled_linear(
    bench_name: &str,
    rel_file: &str,
    entry_fn: &str,
    small_n: usize,
) -> TestRes {
    let base = read_approx_quant_module(rel_file)?;
    let full = format!("{base}\nmain() -> int = {entry_fn}(1);\n");
    let (jit, sym) = compile_opt_jit(&full, entry_fn)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        bench_name,
        small_n,
        5,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))),
        |arg_res| {
            let Ok(arg) = arg_res else {
                return Err("scalar arg failed".to_owned());
            };
            let out = jit
                .call_by_name_owned(sym, &mut rt, &[arg])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected inline int output".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "{bench_name} returned non-positive sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "{bench_name} leaked heap objects"
    );
    log_report(&rep);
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

fn run_compiled_o1(bench_name: &str, rel_file: &str, entry_fn: &str, small_n: usize) -> TestRes {
    let base = read_approx_quant_module(rel_file)?;
    let full = format!("{base}\nmain() -> int = {entry_fn}(1);\n");
    let (jit, sym) = compile_opt_jit(&full, entry_fn)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        bench_name,
        small_n,
        7,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))),
        |arg_res| {
            let Ok(arg) = arg_res else {
                return Err("scalar arg failed".to_owned());
            };
            let out = jit
                .call_by_name_owned(sym, &mut rt, &[arg])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected inline int output".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "{bench_name} returned non-positive sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "{bench_name} leaked heap objects"
    );
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_approx_quant_microscale_linear_pmu_scaling() -> TestRes {
    run_compiled_linear(
        "r9_approx_quant_microscale_32_to_256",
        "approx_quant/microscale.zed",
        "microscale_bench_linear",
        32,
    )
}

#[test]
fn r9_approx_quant_ozaki_dot_linear_pmu_scaling() -> TestRes {
    run_compiled_linear(
        "r9_approx_quant_ozaki_dot_64_to_512",
        "approx_quant/ozaki_ii.zed",
        "ozaki_bench_dot_linear",
        64,
    )
}

#[test]
fn r9_approx_quant_formats_o1_lookup_pmu_scaling() -> TestRes {
    run_compiled_o1(
        "r9_approx_quant_formats_o1_100_to_800",
        "approx_quant/formats.zed",
        "formats_bench_o1_lookup",
        100,
    )
}

#[test]
fn r9_approx_quant_fast_math_o1_policy_pmu_scaling() -> TestRes {
    run_compiled_o1(
        "r9_approx_quant_fast_math_o1_100_to_800",
        "approx_quant/fast_math.zed",
        "fast_math_bench_o1_policy",
        100,
    )
}

#[test]
fn r9_approx_quant_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "r9_approx_quant_neg_quadratic",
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
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "r9_approx_quant_neg_alloc",
        32,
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
        "expected UnexpectedAllocation"
    );

    let lin_rep = check_scaling(
        "r9_approx_quant_neg_sublinear",
        1024,
        3,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(31) ^ 0x9e37_79b9)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc: u64 = 1;
            for &x in xs {
                acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
