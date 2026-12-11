//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01b/live-debug`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the real self-hosted pure-Zed `live_debug` submodules (`timeline.zed`,
//! `replay_edit.zed`, `provenance.zed`, `nan_origin.zed`) via Cranelift JIT once outside
//! all measured closures, pre-allocating `1x -> 8x` timeline fixtures on `RtHeap`
//! (`live_objects() == 0` verified in `Drop` and per-call leak checks, zero `RefCell`):
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) full timeline
//!    `ZEDRLOG1` encode/decode + BLAKE3 checkpoints + midpoint `Replay/Continue` dirty-cone
//!    recompute (`64 -> 512` ticks);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) KeyPath
//!    provenance backward lineage walk + strict RFC-8259 JSON emission (`128 -> 1,024` nodes);
//! 3. Constant `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`) direct checkpoint seek on
//!    pre-allocated `1,024 -> 8,192`-tick timelines AND disabled `--debug-nan-origin` bypass
//!    across `1,024 -> 8,192` stages;
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under
//!    `ExpectZero` (`UnexpectedAllocation`), and linear under `Sublinear` all fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CompiledHarness {
    jit: JitModule,
    fn_build_tl: FuncId,
    fn_seek_o1: FuncId,
    fn_timeline_replay: FuncId,
    fn_prov_json: FuncId,
    fn_nan_bypass: FuncId,
}

struct OwnedTimelineFixture {
    ctx: RtContext,
    tl_handle: Option<OwnedWord>,
    live_baseline: u64,
    target_tick: i64,
}

impl Drop for OwnedTimelineFixture {
    fn drop(&mut self) {
        if let Some(w) = self.tl_handle.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "JIT timeline fixture leaked RtHeap objects"
        );
    }
}

const BENCH_WRAPPERS: &str = r#"
bench_build_tl(n: int) -> TlTimeline = tl_build_fixture_timeline(n);
bench_seek_o1(tl: TlTimeline, tick: int) -> int = tl_seek_checkpoint_o1(tl, tick);

bench_timeline_and_replay(n_ticks: int) -> int = {
    empty_b: [int] = [];
    evs = loop {
        initial t = 0;
        initial .out: [TlPortEvent] = [];
        while t < n_ticks;
        out' = out.push(TlPortEvent(
            tag: tl_tag_clock(), path: empty_b, has_payload: false, payload: empty_b,
            wall_ns: 1700000000 + t * 1000, mono_ns: t * 1000,
        ));
        t' = t + 1;
    }.out;
    wire = tl_encode_zedrlog1(evs);
    dec = tl_decode_zedrlog1(wire);
    tl = tl_build_fixture_timeline(n_ticks);
    rep_sum = bench_replay_continue_linear(n_ticks);
    if dec.ok && dec.events.len == n_ticks && rep_sum > 0 {
        tl.tick_count + wire.len + rep_sum
    } else {
        -1
    }
};

bench_prov_trace_json(n_nodes: int) -> int = bench_provenance_trace_json(n_nodes);
bench_nan_disabled_o1(stage_count: int) -> int = nan_disabled_bypass_o1(false, stage_count, stage_count div 2);
main() -> int = 0;
"#;

fn find_func_id(unit: &zed_driver::CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    elab.module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_harness() -> Result<CompiledHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tl_src = fs::read_to_string(root.join("zed/tooling/live_debug/timeline.zed"))?;
    let re_src = fs::read_to_string(root.join("zed/tooling/live_debug/replay_edit.zed"))?;
    let prov_src = fs::read_to_string(root.join("zed/tooling/live_debug/provenance.zed"))?;
    let nan_src = fs::read_to_string(root.join("zed/tooling/live_debug/nan_origin.zed"))?;
    let src = format!("{tl_src}\n\n{re_src}\n\n{prov_src}\n\n{nan_src}\n\n{BENCH_WRAPPERS}\n");
    let mut unit = compile_source_with_mode(
        "r9_live_debug_bench.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let fn_build_tl = find_func_id(&unit, "bench_build_tl")?;
    let fn_seek_o1 = find_func_id(&unit, "bench_seek_o1")?;
    let fn_timeline_replay = find_func_id(&unit, "bench_timeline_and_replay")?;
    let fn_prov_json = find_func_id(&unit, "bench_prov_trace_json")?;
    let fn_nan_bypass = find_func_id(&unit, "bench_nan_disabled_o1")?;
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let mod_c = elab.module.clone();
    let rc_c = elab.rc_plan.clone();
    let jit = JitModule::compile(
        &mod_c,
        &rc_c,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok(CompiledHarness {
        jit,
        fn_build_tl,
        fn_seek_o1,
        fn_timeline_replay,
        fn_prov_json,
        fn_nan_bypass,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_live_debug_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= hard cap {:.1}x",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if !cfg!(debug_assertions) {
        assert!(
            !rep.above_preferred,
            "{} work {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > preferred {:.1}x",
                rep.name,
                br,
                PREFERRED_RATIO
            );
        }
    }
    Ok(())
}

fn assert_sublinear(rep: &ScalingReport, max_work: f64, bytes_exp: BytesExpectation) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: max_work,
    })?;
    rep.assert_bytes(bytes_exp)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_work,
            "{} bytes {:.2}x > {:.2}x",
            rep.name,
            br,
            max_work
        );
    }
    Ok(())
}

fn make_timeline_fixture(h: &CompiledHarness, n: usize) -> OwnedTimelineFixture {
    let mut ctx = RtContext::default();
    let n_arg = OwnedWord::int(n as i64);
    let tl_handle = h
        .jit
        .call_func_owned(h.fn_build_tl, &mut ctx, &[&n_arg])
        .ok();
    let live_baseline = ctx.heap.live_objects();
    assert!(
        tl_handle.is_some() && live_baseline > 0,
        "timeline fixture init failed"
    );
    OwnedTimelineFixture {
        ctx,
        tl_handle,
        live_baseline,
        target_tick: (n / 2) as i64,
    }
}

fn call_i64_driver(h: &CompiledHarness, func: FuncId, n: i64, ctx: &mut RtContext) -> i64 {
    let arg = OwnedWord::int(n);
    let out = h.jit.call_func_owned(func, ctx, &[&arg]).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(val > 0, "expected positive driver output, got {val}");
    assert_eq!(ctx.heap.live_objects(), 0, "driver leaked RtHeap objects");
    black_box(val)
}

fn call_seek_batch(h: &CompiledHarness, fx: &mut OwnedTimelineFixture) -> i64 {
    let OwnedTimelineFixture {
        ctx,
        tl_handle,
        live_baseline,
        target_tick,
    } = fx;
    let Some(tl_ref) = tl_handle.as_ref() else {
        return black_box(-1);
    };
    let tick_arg = OwnedWord::int(*target_tick);
    let mut acc = 0i64;
    for _ in 0..64 {
        let out = h
            .jit
            .call_func_owned(h.fn_seek_o1, ctx, &[tl_ref, &tick_arg])
            .ok();
        let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
        if let Some(w) = out {
            let _ = ctx.heap.release(w);
        }
        assert!(val > 0, "expected positive checkpoint digest, got {val}");
        acc = acc.wrapping_add(val);
    }
    assert_eq!(
        ctx.heap.live_objects(),
        *live_baseline,
        "O(1) seek mutated RtHeap live count"
    );
    black_box(acc)
}

fn bench_linear_drivers(h: &CompiledHarness) -> BenchRes {
    let mut ctx = RtContext::default();
    let r_rep = check_scaling(
        "r9_live_debug_timeline_replay_continue_64_to_512",
        64,
        8,
        |n| n as i64,
        |&n| call_i64_driver(h, h.fn_timeline_replay, n, &mut ctx),
    )?;
    assert_linear(&r_rep, BytesExpectation::MustAllocate)?;

    let r_prov = check_scaling(
        "r9_live_debug_provenance_trace_json_128_to_1024",
        128,
        8,
        |n| n as i64,
        |&n| call_i64_driver(h, h.fn_prov_json, n, &mut ctx),
    )?;
    assert_linear(&r_prov, BytesExpectation::MustAllocate)
}

fn bench_o1_drivers(h: &CompiledHarness) -> BenchRes {
    // Pre-allocate 1x and 8x timelines once outside `check_scaling` (zero `RefCell`,
    // zero setup/drop overhead inside the PMU measurement window).
    let mut fx_small = make_timeline_fixture(h, 1024);
    let mut fx_large = make_timeline_fixture(h, 8192);
    let r_seek = check_scaling(
        "r9_live_debug_o1_checkpoint_seek_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            call_seek_batch(h, fx)
        },
    )?;
    assert_sublinear(&r_seek, 1.5, BytesExpectation::ExpectZero)?;
    assert_eq!(r_seek.bytes_small, 0);
    assert_eq!(r_seek.bytes_large, 0);
    drop(fx_small);
    drop(fx_large);

    let mut ctx = RtContext::default();
    let r_nan = check_scaling(
        "r9_live_debug_o1_nan_origin_disabled_bypass_1024_to_8192",
        1024,
        8,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(n);
            let mut acc = 0i64;
            for _ in 0..64 {
                let out = h
                    .jit
                    .call_func_owned(h.fn_nan_bypass, &mut ctx, &[&arg])
                    .ok();
                let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
                if let Some(w) = out {
                    let _ = ctx.heap.release(w);
                }
                assert!(val > 0, "expected positive bypass status, got {val}");
                acc = acc.wrapping_add(val);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    assert_sublinear(&r_nan, 1.5, BytesExpectation::ExpectZero)?;
    assert_eq!(r_nan.bytes_small, 0);
    assert_eq!(r_nan.bytes_large, 0);
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_live_debug",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_live_debug",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "neg_ctrl_linear_under_sublinear_r9_live_debug",
        2_048,
        8,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    eprintln!("[r9_live_debug_scaling] all 3 negative controls PASS");
    Ok(())
}

#[test]
fn r9_live_debug_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_linear_drivers(&h)?;
    bench_o1_drivers(&h)?;
    verify_negative_controls()
}
