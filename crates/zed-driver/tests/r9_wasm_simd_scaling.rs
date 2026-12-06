#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification for `R9-02a/wasm-simd`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed Wasm SIMD128 + Browser Zed0 `JitModule` once outside
//! all measured closures:
//! 1. `r9_ws_lut_groups_linear`: `O(N)` split-`i16` T-MAC LUT group + swizzle
//!    emission (`32 -> 256` groups, `MustAllocate`, `<= 9.0x`, `live_objects == 0`).
//! 2. `r9_ws_simd_ops_linear`: `O(N)` SIMD128 `i8x16.swizzle` + `i32x4.add` stream
//!    emission (`256 -> 2_048` ops, `MustAllocate`, `<= 9.0x`, `live_objects == 0`).
//! 3. `r9_ws_lut_opcode_o1`: `O(1)` zero-allocation opcode & LUT lookup
//!    (`1_024 -> 8_192`, `<= 1.5x` work, **`0 -> 0 B` `BytesExpectation::ExpectZero`**).
//! 4. Explicit quadratic (`WorkLimitExceeded`, no `?`) and `ExpectZero`
//!    (`UnexpectedAllocation`) negative controls.

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
use zed_rt::{OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SIMD_MODULES: [&str; 4] = [
    "zed/backend/wasm_simd/lut_i4.zed",
    "zed/backend/wasm_simd/lut_t158.zed",
    "zed/backend/wasm_simd/browser_zed0.zed",
    "zed/backend/wasm_simd.zed",
];

fn linear_work_cap() -> f64 {
    if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    }
}

fn build_precompiled_simd_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut combined = String::new();
    for rel in SIMD_MODULES {
        combined.push_str(&fs::read_to_string(root.join(rel))?);
        combined.push('\n');
    }
    combined.push_str("main() -> int = wasm_simd_self_check();\n");
    let unit = compile_source("wasm_simd_scaling.zed", &combined, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(format!(
            "compile failed:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn assert_linear_alloc(rep: &ScalingReport) -> TestRes {
    let cap = linear_work_cap();
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio > cap {
        return Err(format!(
            "{}: work ratio {:.2}x > {cap:.2}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes ratio", rep.name))?;
    if br > cap {
        return Err(format!("{}: bytes ratio {:.2}x > {cap:.2}x", rep.name, br).into());
    }
    eprintln!(
        "r9_wasm_simd_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        br,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn r9_wasm_simd_lut_and_stream_scale_linearly() -> TestRes {
    let (unit, jit) = build_precompiled_simd_jit()?;
    let lut_sym = unit
        .interner
        .get("wasm_simd_bench_emit_lut_groups")
        .ok_or("missing wasm_simd_bench_emit_lut_groups")?;
    let ops_sym = unit
        .interner
        .get("ws_i4_bench_emit_ops")
        .ok_or("missing ws_i4_bench_emit_ops")?;

    let rep_lut = check_scaling_fresh(
        "r9_ws_lut_groups_linear",
        32,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let n_i64 = i64::try_from(n).unwrap_or(0);
            let Ok(arg) = OwnedWord::from_scalar(Word::int(n_i64)) else {
                return 0_u64;
            };
            let Ok(out) = jit.call_by_name_owned(lut_sym, &mut ctx, &[&arg]) else {
                return 0_u64;
            };
            let tag = out.as_raw_word().tag();
            let _ = ctx.heap.release(out);
            let _ = ctx.heap.release(arg);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(tag)
        },
    )?;
    assert_linear_alloc(&rep_lut)?;

    let rep_ops = check_scaling_fresh(
        "r9_ws_simd_ops_linear",
        256,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let n_i64 = i64::try_from(n).unwrap_or(0);
            let Ok(arg) = OwnedWord::from_scalar(Word::int(n_i64)) else {
                return 0_u64;
            };
            let Ok(out) = jit.call_by_name_owned(ops_sym, &mut ctx, &[&arg]) else {
                return 0_u64;
            };
            let tag = out.as_raw_word().tag();
            let _ = ctx.heap.release(out);
            let _ = ctx.heap.release(arg);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(tag)
        },
    )?;
    assert_linear_alloc(&rep_ops)
}

#[test]
fn r9_wasm_simd_lut_opcode_lookup_o1_zero_alloc() -> TestRes {
    let (unit, jit) = build_precompiled_simd_jit()?;
    let o1_sym = unit
        .interner
        .get("wasm_simd_bench_o1_lookup")
        .ok_or("missing wasm_simd_bench_o1_lookup")?;

    let rep = check_scaling_fresh(
        "r9_ws_lut_opcode_o1",
        1024,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let mut acc = 0_u64;
            let base = i64::try_from(n).unwrap_or(0);
            for k in 0..64_i64 {
                let Ok(arg) = OwnedWord::from_scalar(Word::int(base + k)) else {
                    return 0_u64;
                };
                let Ok(out) = jit.call_by_name_owned(o1_sym, &mut ctx, &[&arg]) else {
                    return 0_u64;
                };
                acc = acc.wrapping_add(out.as_raw_word().payload());
                let _ = ctx.heap.release(out);
                let _ = ctx.heap.release(arg);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "r9_wasm_simd_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {} B",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn r9_wasm_simd_scaling_negative_controls() -> TestRes {
    let quad_err = check_scaling(
        "r9_ws_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic control, got {quad_err:?}"
    );

    let alloc = check_scaling(
        "r9_ws_neg_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![0xfd; n];
            black_box(v.len())
        },
    )?;
    let bytes_err = alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {bytes_err:?}"
    );
    Ok(())
}
