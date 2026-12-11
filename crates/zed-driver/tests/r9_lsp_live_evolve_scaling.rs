//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-00b/lsp-live-evolve`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles the self-hosted LSP live-evolution bundle via Cranelift JIT once outside
//! all measured closures, pre-allocates `1x -> 8x` `LiveEvolveSession` handles on `RtHeap`
//! (`live_objects() == 0` verified on every call and `Drop`, zero interior mutability,
//! asserting `val > 0` on every driver), and verifies:
//! 1. Single-function body-only `textDocument/didChange -> zed/livePatch` (`1,088 -> 8,704`
//!    function slots): `O(1)` / sublinear (`<= 1.5x` `RetiredInstructions` and `<= 1.5x` bytes,
//!    `MustAllocate`);
//! 2. `O(1)` `zed/liveStatus` slot lookup and `AlphaCutoff` no-op probe (`1,088 -> 8,704`
//!    function slots): `<= 1.5x` `RetiredInstructions` with strict `ExpectZero` (`0 -> 0 B`);
//! 3. Linear full dirty-cone interface migration and `ReconcileState` sweep (`64 -> 512`
//!    slots, `128 -> 1,024` roots): `<= 9.0x` preferred / `< 10.5x` hard cap (`MustAllocate`);
//! 4. All 3 negative controls proving `WorkLimitExceeded` (quadratic), `UnexpectedAllocation`
//!    (allocating under `ExpectZero`), and `SublinearLimitExceeded` (linear full-table scan
//!    under `WorkExpectation::Sublinear { max_ratio: 1.5 }`) fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LIVE_EVOLVE_BUNDLE: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/repl/futamura_zir_wx.zed",
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_core/live_evolve/root_index.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/patch_commit.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

struct CompiledLiveHarness {
    jit: JitModule,
    fn_build_sess: FuncId,
    fn_body_patch_o1: FuncId,
    fn_status_alpha_o1: FuncId,
    fn_iface_migrate_linear: FuncId,
    fn_linear_scan_neg: FuncId,
}

struct OwnedSession {
    ctx: RtContext,
    sess: Option<OwnedWord>,
}

impl Drop for OwnedSession {
    fn drop(&mut self) {
        if let Some(w) = self.sess.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "OwnedSession leaked RtHeap"
        );
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn compile_harness() -> Result<CompiledLiveHarness, Box<dyn Error>> {
    let mut src = String::new();
    for &rel in LIVE_EVOLVE_BUNDLE {
        src.push_str(&fs::read_to_string(repo_root().join(rel))?);
        src.push('\n');
    }
    src.push_str(
        r#"

b_build_sess(n: int) -> LiveEvolveSession = le_build_session(n, lsp_cap_live_patch() + lsp_cap_eval(), true);
b_body_patch_o1(sess: LiveEvolveSession, new_alpha: int) -> int = le_bench_body_only_did_change_o1(sess, new_alpha);
b_status_alpha_o1(sess: LiveEvolveSession, slot_id: int, probe_alpha: int, probe_sig: int) -> int =
    le_status_and_alpha_cutoff_o1(sess, slot_id, probe_alpha, probe_sig);
b_iface_migrate_linear(n: int) -> int = le_bench_interface_migration_linear(n);
b_linear_scan_neg(sess: LiveEvolveSession) -> int = le_bench_linear_scan_neg(sess);
main() -> int = 0;
"#,
    );
    let mut unit = compile_source_with_mode(
        "r9_lsp_live_evolve_scaling",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_build_sess = find_func(&unit, "b_build_sess")?;
    let fn_body_patch_o1 = find_func(&unit, "b_body_patch_o1")?;
    let fn_status_alpha_o1 = find_func(&unit, "b_status_alpha_o1")?;
    let fn_iface_migrate_linear = find_func(&unit, "b_iface_migrate_linear")?;
    let fn_linear_scan_neg = find_func(&unit, "b_linear_scan_neg")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok(CompiledLiveHarness {
        jit,
        fn_build_sess,
        fn_body_patch_o1,
        fn_status_alpha_o1,
        fn_iface_migrate_linear,
        fn_linear_scan_neg,
    })
}

fn build_owned_session(h: &CompiledLiveHarness, n: i64) -> Result<OwnedSession, Box<dyn Error>> {
    let mut ctx = RtContext::default();
    let arg = OwnedWord::int(n);
    let sess = h.jit.call_func_owned(h.fn_build_sess, &mut ctx, &[&arg])?;
    Ok(OwnedSession {
        ctx,
        sess: Some(sess),
    })
}

fn call_i64_checked(
    jit: &JitModule,
    func: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> i64 {
    let live_before = ctx.heap.live_objects();
    let out = jit.call_func_owned(func, ctx, args).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(owned) = out {
        let _ = ctx.heap.release(owned);
    }
    assert!(val > 0, "scaling driver returned non-positive value {val}");
    assert_eq!(ctx.heap.live_objects(), live_before, "RtHeap leak detected");
    black_box(val)
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_lsp_live_evolve_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn bench_body_only_did_change_o1(h: &CompiledLiveHarness) -> BenchRes {
    let mut small = build_owned_session(h, 1088)?;
    let mut large = build_owned_session(h, 8704)?;
    let new_alpha = OwnedWord::int(7777);
    let rep = check_scaling(
        "r9_lsp_live_body_only_did_change_o1_1088_to_8704",
        1088,
        8,
        |n| n > 1088,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let Some(sess) = p.sess.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_body_patch_o1, &mut p.ctx, &[sess, &new_alpha])
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= 1.5,
        "body-only livePatch bytes {:.2}x > O(1) 1.5x",
        br
    );
    Ok(())
}

fn bench_status_and_alpha_cutoff_o1(h: &CompiledLiveHarness) -> BenchRes {
    let mut small = build_owned_session(h, 1088)?;
    let mut large = build_owned_session(h, 8704)?;
    let rep = check_scaling(
        "r9_lsp_live_status_and_alpha_cutoff_o1_1088_to_8704",
        1088,
        8,
        |n| {
            // Exercise a non-(i % 4 == 0) slot (rem = 1) aligned with dag_build_workspace_linear.
            let sid = ((n / 2) + 1) as i64;
            let b = (sid / 4) * 4;
            (
                n > 1088,
                OwnedWord::int(sid),
                OwnedWord::int(b + 22),
                OwnedWord::int(b + 202),
            )
        },
        |(is_large, sid, alpha, sig)| {
            let p = if *is_large { &mut large } else { &mut small };
            let Some(sess) = p.sess.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(
                &h.jit,
                h.fn_status_alpha_o1,
                &mut p.ctx,
                &[sess, sid, alpha, sig],
            )
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_interface_migration_linear(h: &CompiledLiveHarness) -> BenchRes {
    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "r9_lsp_live_iface_migration_reconcile_linear_64_to_512",
        64,
        8,
        |n| OwnedWord::int(n as i64),
        |arg| call_i64_checked(&h.jit, h.fn_iface_migrate_linear, &mut ctx, &[arg]),
    )?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "RtHeap leak in linear migration bench"
    );
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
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
    Ok(())
}

fn verify_negative_controls(h: &CompiledLiveHarness) -> BenchRes {
    // 1. Quadratic loop must fail `check_scaling` with `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_lsp_live_evolve",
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

    // 2. Heap-allocating workload must fail `ExpectZero` with `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_lsp_live_evolve",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear full-slot scan must fail `Sublinear { max_ratio: 1.5 }` with `SublinearLimitExceeded`.
    let mut small = build_owned_session(h, 128)?;
    let mut large = build_owned_session(h, 1024)?;
    let neg_sub = check_scaling(
        "neg_ctrl_linear_slot_scan_r9_lsp_live_evolve",
        128,
        8,
        |n| n > 128,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let Some(sess) = p.sess.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_linear_scan_neg, &mut p.ctx, &[sess])
        },
    )?;
    log_report(&neg_sub);
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_lsp_live_evolve_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_body_only_did_change_o1(&h)?;
    bench_status_and_alpha_cutoff_o1(&h)?;
    bench_interface_migration_linear(&h)?;
    verify_negative_controls(&h)
}
