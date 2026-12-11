//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01a/agent-api`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the real self-hosted pure-Zed `repair_rpc.zed`, `mcp_stdio.zed`, and
//! `semantic_diff.zed` modules via Cranelift JIT once outside all measured closures:
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) semantic
//!    diff + topological `--impact` worklist (`128 -> 1,024` units);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) structured
//!    JSON `DiagDoc` + closed-repair patch RPC batch (`64 -> 512` records);
//! 3. Constant `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`) alpha-unchanged fast-path early
//!    cutoff on pre-allocated `1,024 -> 8,192`-unit snapshots AND `O(1)` MCP dispatch lookup;
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under
//!    `ExpectZero` (`UnexpectedAllocation`), and linear under `Sublinear` all fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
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

struct AgentBenchHarness {
    jit: JitModule,
    fn_sdiff_impact: FuncId,
    fn_repair_batch: FuncId,
    fn_build_snap: FuncId,
    fn_alpha_fast: FuncId,
    fn_mcp_dispatch: FuncId,
}

struct SnapPairFixture {
    ctx: RtContext,
    old_snap: Option<OwnedWord>,
    new_snap: Option<OwnedWord>,
    slot: i64,
}

impl Drop for SnapPairFixture {
    fn drop(&mut self) {
        if let Some(w) = self.new_snap.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.old_snap.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "JIT snapshot fixture leaked RtHeap objects"
        );
    }
}

const BENCH_WRAPPERS: &str = r#"
bench_build_snap(n: int) -> UnitSnapshot = {
    count = if n < 1 { 1 } else { n };
    lp = loop i {
        while i < count;
        initial .ids: [int] = [];
        initial .sigs: [int] = [];
        initial .bodies: [int] = [];
        ids' = ids.push(i);
        sigs' = sigs.push(i * 17 + 3);
        bodies' = bodies.push(i * 31 + 7);
    };
    UnitSnapshot(unit_ids: lp.ids, sig_hashes: lp.sigs, body_hashes: lp.bodies)
};
bench_alpha_fast(a: UnitSnapshot, b: UnitSnapshot, slot: int) -> int =
    sdiff_alpha_unchanged_fast(a, b, slot);
bench_mcp_o1(seed: int) -> int =
    mcp_dispatch_status_o1(true, false, mcp_m_tools_call(), (seed mod 6) + 1, 3);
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

fn compile_harness() -> Result<AgentBenchHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let rep_src = fs::read_to_string(root.join("zed/tooling/agent_api/repair_rpc.zed"))?;
    let mcp_src = fs::read_to_string(root.join("zed/tooling/agent_api/mcp_stdio.zed"))?;
    let sdiff_src = fs::read_to_string(root.join("zed/tooling/agent_api/semantic_diff.zed"))?;
    let src = format!("{rep_src}\n\n{mcp_src}\n\n{sdiff_src}\n\n{BENCH_WRAPPERS}\n");
    let mut unit = compile_source_with_mode(
        "r9_agent_bench.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let fn_sdiff_impact = find_func_id(&unit, "bench_semantic_diff_impact")?;
    let fn_repair_batch = find_func_id(&unit, "bench_repair_diag_batch")?;
    let fn_build_snap = find_func_id(&unit, "bench_build_snap")?;
    let fn_alpha_fast = find_func_id(&unit, "bench_alpha_fast")?;
    let fn_mcp_dispatch = find_func_id(&unit, "bench_mcp_o1")?;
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
    Ok(AgentBenchHarness {
        jit,
        fn_sdiff_impact,
        fn_repair_batch,
        fn_build_snap,
        fn_alpha_fast,
        fn_mcp_dispatch,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_agent_api_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_o1_zero_alloc(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_linear_workloads(h: &AgentBenchHarness) -> BenchRes {
    let r_diff = check_scaling(
        "r9_agent_semantic_diff_impact_128_to_1024",
        128,
        8,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h.jit.call_func_owned(h.fn_sdiff_impact, ctx, &[&arg]).ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(val, *n * 10 + 1);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_linear(&r_diff, BytesExpectation::MustAllocate)?;

    let r_rep = check_scaling(
        "r9_agent_diag_json_and_patch_rpc_64_to_512",
        64,
        8,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h.jit.call_func_owned(h.fn_repair_batch, ctx, &[&arg]).ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!(val >= 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_linear(&r_rep, BytesExpectation::MustAllocate)
}

fn bench_o1_fast_paths(h: &AgentBenchHarness) -> BenchRes {
    let r_alpha = check_scaling(
        "r9_agent_o1_alpha_unchanged_cutoff_1024_to_8192",
        1024,
        8,
        |n| {
            let mut ctx = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let old_snap = h
                .jit
                .call_func_owned(h.fn_build_snap, &mut ctx, &[&n_arg])
                .ok();
            let new_snap = h
                .jit
                .call_func_owned(h.fn_build_snap, &mut ctx, &[&n_arg])
                .ok();
            RefCell::new(SnapPairFixture {
                ctx,
                old_snap,
                new_snap,
                slot: (n / 2) as i64,
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let SnapPairFixture {
                ctx,
                old_snap,
                new_snap,
                slot,
            } = &mut *g;
            assert!(old_snap.is_some() && new_snap.is_some());
            let (Some(a), Some(b)) = (old_snap.as_ref(), new_snap.as_ref()) else {
                return black_box(-1);
            };
            let live_before = ctx.heap.live_objects();
            let s_arg = OwnedWord::int(*slot);
            let out = h
                .jit
                .call_func_owned(h.fn_alpha_fast, ctx, &[a, b, &s_arg])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(val, 1);
            assert_eq!(ctx.heap.live_objects(), live_before);
            black_box(val)
        },
    )?;
    assert_o1_zero_alloc(&r_alpha)?;

    let r_mcp = check_scaling(
        "r9_agent_o1_mcp_dispatch_lookup_1024_to_8192",
        1024,
        8,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h.jit.call_func_owned(h.fn_mcp_dispatch, ctx, &[&arg]).ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!((1..=6).contains(&val));
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_o1_zero_alloc(&r_mcp)
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_agent_api",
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
        "neg_ctrl_alloc_under_expect_zero_r9_agent_api",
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
        "neg_ctrl_linear_under_sublinear_r9_agent_api",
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
    Ok(())
}

#[test]
fn r9_agent_api_diff_repair_and_mcp_pmu_scaling() -> BenchRes {
    let h = compile_harness()?;
    bench_linear_workloads(&h)?;
    bench_o1_fast_paths(&h)?;
    verify_negative_controls()
}
