#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification for `R9-02a/edge-oracle`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles all 23 pure-Zed edge backend & oracle modules (`wasm`, `wasm_simd`,
//! `mcu`, `hdl`, `edge_tests`, `edge_tests/cross_bridge`) into a single `JitModule`
//! outside all measured closures and proves:
//! 1. `r9_edge_3way_compile_sweep_linear`: linear `O(N)` cross-target 3-way compilation
//!    sweep (WasmGC + Wasm SIMD128 + MCU RV32IM + HDL SV2012, `16 -> 128`, `MustAllocate`,
//!    `<= 9.0x` preferred, `out_len >= n`, `live_objects() == 0`).
//! 2. `r9_edge_capability_o1`: `O(1)` zero-allocation cross-target capability &
//!    `TargetHooks` probe across ALL 4 sealed backends (`1_024 -> 8_192`, `<= 1.5x` work,
//!    `0 -> 0 B` `BytesExpectation::ExpectZero`).
//! 3. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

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

type BenchRes = Result<(), Box<dyn Error>>;

const ALL_EDGE_MODULES: &[&str] = &[
    "zed/backend/wasm/binary.zed",
    "zed/backend/wasm/gc.zed",
    "zed/backend/wasm/wasi.zed",
    "zed/backend/wasm.zed",
    "zed/backend/wasm_simd/lut_i4.zed",
    "zed/backend/wasm_simd/lut_t158.zed",
    "zed/backend/wasm_simd/browser_zed0.zed",
    "zed/backend/wasm_simd.zed",
    "zed/backend/mcu/targets.zed",
    "zed/backend/mcu/fixed.zed",
    "zed/backend/mcu/cordic.zed",
    "zed/backend/mcu/layout.zed",
    "zed/backend/mcu/emit.zed",
    "zed/backend/mcu.zed",
    "zed/backend/hdl/targets.zed",
    "zed/backend/hdl/digest.zed",
    "zed/backend/hdl/graph.zed",
    "zed/backend/hdl/pipeline.zed",
    "zed/backend/hdl/circuits.zed",
    "zed/backend/hdl/verilog.zed",
    "zed/backend/hdl.zed",
    "zed/backend/edge_tests.zed",
    "zed/backend/edge_tests/cross_bridge.zed",
];

fn linear_work_cap() -> f64 {
    if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    }
}

fn build_precompiled_edge_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut src = String::new();
    for rel in ALL_EDGE_MODULES {
        src.push_str(&fs::read_to_string(root.join(rel))?);
        src.push('\n');
    }
    src.push_str("main() -> int = edge_tests_self_check();\n");
    let unit = compile_source_with_mode(
        "r9_edge_oracle_scaling.zed",
        &src,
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

fn build_mcu_slots_bytes(n_slots: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity((n_slots + 4) * 4);
    for _ in 0..4 {
        out.extend_from_slice(&[3, 4, 0, 2]);
    }
    for i in 0..n_slots {
        let kind = if (i & 1) == 0 { 1 } else { 2 };
        out.extend_from_slice(&[kind, 4, 0, 2]);
    }
    out
}

fn build_mcu_ir_bytes(n_ops: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity((n_ops + 1) * 4);
    for i in 0..n_ops {
        let op = match i % 5 {
            0 => 1, // ADD
            1 => 2, // SUB
            2 => 3, // MUL
            3 => 5, // SHL
            _ => 6, // ASHR
        };
        let rd = 3 + ((i % 4) as u8);
        let r1 = 3 + (((i + 1) % 4) as u8);
        let r2 = if op == 5 || op == 6 {
            ((i % 7) + 1) as u8
        } else {
            3 + (((i + 2) % 4) as u8)
        };
        out.extend_from_slice(&[op, rd, r1, r2]);
    }
    out.extend_from_slice(&[10, 0, 0, 0]);
    out
}

struct EdgeSweepFixture {
    n: usize,
    ctx: RtContext,
    slots: Option<OwnedWord>,
    ir: Option<OwnedWord>,
}

impl EdgeSweepFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::default();
        let slots = ctx.heap.alloc_bytes_owned(&build_mcu_slots_bytes(n)).ok();
        let ir = ctx.heap.alloc_bytes_owned(&build_mcu_ir_bytes(n)).ok();
        Self { n, ctx, slots, ir }
    }
}

impl Drop for EdgeSweepFixture {
    fn drop(&mut self) {
        if let Some(w) = self.slots.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.ir.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "EdgeSweepFixture leaked objects"
        );
    }
}

fn assert_linear_alloc(rep: &ScalingReport) -> BenchRes {
    let cap = linear_work_cap();
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio > cap {
        return Err(format!("{}: work {:.2}x > {cap:.2}x", rep.name, rep.work_ratio).into());
    }
    let br = rep.bytes_ratio.ok_or("missing bytes ratio")?;
    if br > cap {
        return Err(format!("{}: bytes {:.2}x > {cap:.2}x", rep.name, br).into());
    }
    eprintln!(
        "r9_edge_oracle_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B)",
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
fn r9_edge_3way_compile_sweep_scales_linearly() -> BenchRes {
    let (unit, jit) = build_precompiled_edge_jit()?;
    let sweep_sym = unit
        .interner
        .get("edge_bench_3way_compile_sweep")
        .ok_or("missing edge_bench_3way_compile_sweep")?;

    let rep = check_scaling_fresh(
        "r9_edge_3way_compile_sweep_linear",
        16,
        5,
        EdgeSweepFixture::new,
        |mut fix| {
            let live_before = fix.ctx.heap.live_objects();
            let n_i64 = i64::try_from(fix.n).unwrap_or(0);
            let arg_n = OwnedWord::from_scalar(Word::int(n_i64));
            assert!(arg_n.is_ok(), "scalar arg failed");
            assert!(
                fix.slots.is_some() && fix.ir.is_some(),
                "missing pre-allocated MCU fixture"
            );
            let mut total = -1_i64;
            if let (Ok(arg), Some(slots), Some(ir)) = (arg_n, fix.slots.as_ref(), fix.ir.as_ref()) {
                let res = jit.call_by_name_owned(sweep_sym, &mut fix.ctx, &[&arg, slots, ir]);
                assert!(res.is_ok(), "3-way sweep JIT call failed");
                if let Ok(out) = res {
                    let raw = out.as_raw_word();
                    assert_eq!(raw.tag(), zed_rt::tag::INT);
                    total = raw.payload() as i64;
                    let _ = fix.ctx.heap.release(out);
                }
                let _ = fix.ctx.heap.release(arg);
            }
            assert!(
                total >= n_i64,
                "3-way sweep failed/empty: {total} < {n_i64}"
            );
            assert_eq!(fix.ctx.heap.live_objects(), live_before);
            (black_box(total as u64), fix)
        },
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r9_edge_capability_o1_zero_alloc() -> BenchRes {
    let (unit, jit) = build_precompiled_edge_jit()?;
    let o1_sym = unit
        .interner
        .get("edge_bench_all_targets_o1_probe")
        .ok_or("missing edge_bench_all_targets_o1_probe")?;

    let rep = check_scaling_fresh(
        "r9_edge_capability_o1",
        1024,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let mut acc = 0_u64;
            let base = i64::try_from(n).unwrap_or(0);
            for k in 0..64_i64 {
                let arg = OwnedWord::from_scalar(Word::int(base + k));
                assert!(arg.is_ok(), "o1 scalar arg failed");
                if let Ok(a) = arg {
                    let res = jit.call_by_name_owned(o1_sym, &mut ctx, &[&a]);
                    assert!(res.is_ok(), "o1 JIT call failed");
                    if let Ok(out) = res {
                        let raw = out.as_raw_word();
                        assert_eq!(raw.tag(), zed_rt::tag::INT);
                        acc = acc.wrapping_add(raw.payload());
                        let _ = ctx.heap.release(out);
                    }
                    let _ = ctx.heap.release(a);
                }
            }
            assert!(acc > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            (black_box(acc), ctx)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "r9_edge_oracle_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {} B",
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
fn r9_edge_oracle_scaling_negative_controls() -> BenchRes {
    let (unit, jit) = build_precompiled_edge_jit()?;
    let lin_sym = unit
        .interner
        .get("edge_bench_linear_scan_neg")
        .ok_or("missing edge_bench_linear_scan_neg")?;

    let quad_err = check_scaling(
        "r9_edge_neg_quadratic",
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
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    let alloc_rep = check_scaling(
        "r9_edge_neg_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![0x3c; n];
            black_box(v.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );

    let lin_rep = check_scaling_fresh(
        "r9_edge_neg_linear_as_sublinear",
        2048,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let arg = OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0)));
            assert!(arg.is_ok(), "neg linear arg failed");
            let mut bits = 0_u64;
            if let Ok(a) = arg {
                let res = jit.call_by_name_owned(lin_sym, &mut ctx, &[&a]);
                assert!(res.is_ok(), "neg linear JIT call failed");
                if let Ok(out) = res {
                    let raw = out.as_raw_word();
                    assert_eq!(raw.tag(), zed_rt::tag::INT);
                    bits = raw.payload();
                    let _ = ctx.heap.release(out);
                }
                let _ = ctx.heap.release(a);
            }
            assert!(bits > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            (black_box(bits), ctx)
        },
    )?;
    let sub_err = lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 });
    assert!(
        matches!(sub_err, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got {sub_err:?} (ratio={:.2}x)",
        lin_rep.work_ratio
    );
    Ok(())
}
