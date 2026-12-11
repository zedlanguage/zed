#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification for `R9-02a/hdl-synth`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles the 7-module pure-Zed HDL synthesis stack into a single `JitModule`
//! outside all measured closures:
//! 1. `r9_hdl_synth_pipeline_linear`: `O(V + E)` combinational-loop check +
//!    wavefront/pipeline scheduling + independent verification + SystemVerilog-2012
//!    emission (`32 -> 256` ops, `MustAllocate`, `<= 9.0x`, `live_objects == 0`).
//! 2. `r9_hdl_sim_cycles_linear`: `O(C)` cycle-accurate bit-vector RTL simulation
//!    (`128 -> 1_024` cycles, `MustAllocate`, `<= 9.0x`, `live_objects == 0`).
//! 3. `r9_hdl_target_probe_o1`: `O(1)` zero-allocation `HdlTargetHooks` bit-width
//!    and port admissibility probe (`1_024 -> 8_192`, `<= 1.5x` work,
//!    **`0 -> 0 B` `BytesExpectation::ExpectZero`**).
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
use zed_driver::{CompileConfig, CompiledUnit, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const HDL_MODULES: [&str; 7] = [
    "zed/backend/hdl/targets.zed",
    "zed/backend/hdl/digest.zed",
    "zed/backend/hdl/graph.zed",
    "zed/backend/hdl/pipeline.zed",
    "zed/backend/hdl/circuits.zed",
    "zed/backend/hdl/verilog.zed",
    "zed/backend/hdl.zed",
];

fn linear_work_cap() -> f64 {
    if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    }
}

fn build_precompiled_hdl_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut combined = String::new();
    for rel in HDL_MODULES {
        combined.push_str(&fs::read_to_string(root.join(rel))?);
        combined.push('\n');
    }
    combined.push_str(
        "bench_synth_len(n: int) -> int = hdl_bench_synth_pipeline(n).len;\n\
         bench_sim_len(n: int) -> int = hdl_bench_sim_cycles(n).len;\n\
         main() -> int = hdl_self_check();\n",
    );
    let unit = compile_source_with_mode(
        "hdl_synth_scaling.zed",
        &combined,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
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
        "r9_hdl_synth_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B)",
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
fn r9_hdl_synth_pipeline_and_sim_scale_linearly() -> TestRes {
    let (unit, jit) = build_precompiled_hdl_jit()?;
    let synth_sym = unit
        .interner
        .get("bench_synth_len")
        .ok_or("missing bench_synth_len")?;
    let sim_sym = unit
        .interner
        .get("bench_sim_len")
        .ok_or("missing bench_sim_len")?;

    let rep_synth = check_scaling_fresh(
        "r9_hdl_synth_pipeline_linear",
        32,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let n_i64 = i64::try_from(n).unwrap_or(0);
            let Ok(arg) = OwnedWord::from_scalar(Word::int(n_i64)) else {
                return 0_u64;
            };
            let Ok(out) = jit.call_by_name_owned(synth_sym, &mut ctx, &[&arg]) else {
                return 0_u64;
            };
            let raw = out.as_raw_word();
            assert_eq!(raw.tag(), zed_rt::tag::INT);
            let out_len = raw.payload() as i64;
            assert!(
                out_len >= n_i64,
                "synth output unexpectedly empty: {out_len} < {n_i64}"
            );
            let _ = ctx.heap.release(out);
            let _ = ctx.heap.release(arg);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(raw.payload())
        },
    )?;
    assert_linear_alloc(&rep_synth)?;

    let rep_sim = check_scaling_fresh(
        "r9_hdl_sim_cycles_linear",
        128,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let n_i64 = i64::try_from(n).unwrap_or(0);
            let Ok(arg) = OwnedWord::from_scalar(Word::int(n_i64)) else {
                return 0_u64;
            };
            let Ok(out) = jit.call_by_name_owned(sim_sym, &mut ctx, &[&arg]) else {
                return 0_u64;
            };
            let raw = out.as_raw_word();
            assert_eq!(raw.tag(), zed_rt::tag::INT);
            let out_len = raw.payload() as i64;
            assert!(
                out_len >= n_i64,
                "sim waveform unexpectedly short: {out_len} < {n_i64}"
            );
            let _ = ctx.heap.release(out);
            let _ = ctx.heap.release(arg);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(raw.payload())
        },
    )?;
    assert_linear_alloc(&rep_sim)
}

#[test]
fn r9_hdl_target_hooks_probe_o1_zero_alloc() -> TestRes {
    let (unit, jit) = build_precompiled_hdl_jit()?;
    let o1_sym = unit
        .interner
        .get("hdl_bench_o1_target_probe")
        .ok_or("missing hdl_bench_o1_target_probe")?;

    let rep = check_scaling_fresh(
        "r9_hdl_target_probe_o1",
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
            assert!(acc > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "r9_hdl_synth_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {} B",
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
fn r9_hdl_synth_scaling_negative_controls() -> TestRes {
    let quad_err = check_scaling(
        "r9_hdl_neg_quadratic",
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
        "r9_hdl_neg_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![0x5a; n];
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
