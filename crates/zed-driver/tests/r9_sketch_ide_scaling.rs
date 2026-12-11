//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01b/sketch-ide`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles `zed/tooling/sketchbook/{notebook,dag_margin,vscode_proto}.zed` ONCE via
//! Cranelift JIT (`OptLevel::Speed`, proof opts enabled) outside all timed closures:
//!
//! 1. `O(V + E)` full notebook topological build + eval + visual DAG margin layout
//!    (`128 -> 1,024` cells/lines): `MustAllocate`, `<= 9.0x` preferred (`< 10.5x` hard).
//! 2. Sublinear `O(1)` (`<= 1.5x`) single-cell edit early-cutoff recomputation on
//!    pre-built `128 -> 1,024`-cell narrow-waist notebook DAGs (halting propagation at
//!    cell `1` without touching downstream cells `2..N-1`).
//! 3. `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`) pre-built `256 -> 2,048`-cell digest
//!    lookup (`nb_lookup_digest_o1`) AND `O(1)` protocol method dispatch
//!    (`vsp_dispatch_method_o1`).
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under
//!    `ExpectZero` (`UnexpectedAllocation`), and linear under `Sublinear`
//!    (`SublinearLimitExceeded`) all fail closed.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct SketchBenchHarness {
    jit: JitModule,
    fn_full_build_and_margin: FuncId,
    fn_build_nb_state: FuncId,
    fn_edit_early_cutoff: FuncId,
    fn_lookup_digest_o1: FuncId,
    fn_dispatch_o1: FuncId,
}

struct NbStateFixture {
    ctx: RtContext,
    state: Option<OwnedWord>,
    arg_n: OwnedWord,
}

impl Drop for NbStateFixture {
    fn drop(&mut self) {
        if let Some(st) = self.state.take() {
            let _ = self.ctx.heap.release(st);
        }
        let arg = std::mem::replace(&mut self.arg_n, OwnedWord::unit());
        let _ = self.ctx.heap.release(arg);
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "JIT notebook fixture leaked RtHeap objects"
        );
    }
}

const BENCH_DRIVERS: &str = r#"
bench_full_build_and_margin(n: int) -> int = {
    st = nb_eval_full(nb_build_narrow_waist_chain(n));
    ml = dagm_bench_layout_linear(n);
    if st.ok && ml > 0 { st.eval_count + ml } else { -1 }
};

bench_build_nb_state(n: int) -> NbState = nb_eval_full(nb_build_narrow_waist_chain(n));

// Edits cell 0 (`100 -> 200`): stays above narrow-waist threshold 50 so cell 1 cuts off
// immediately in O(1) without traversing cells 2..n-1.
bench_edit_early_cutoff(st: NbState, _n: int) -> int = {
    ed = nb_eval_cell_edit(st, 0, 200);
    if ed.ok && ed.recomputed == 2 && ed.cutoffs == 1 { ed.recomputed * 10 + ed.cutoffs } else { -1 }
};

// Zero-allocation tail-recursive O(1) cell digest lookup (512 probes).
local bench_digest_step(st: NbState, n: int, rep: int, acc: int) -> int =
    if rep >= 512 {
        acc
    } else {
        idx = ((rep * 97 + 13) mod n) else #divByZero -> 0;
        d = nb_lookup_digest_o1(st, idx);
        bench_digest_step(st, n, rep + 1, acc + (if d >= 0 { 1 } else { 0 }))
    };

bench_lookup_digest_o1(st: NbState, n: int) -> int = bench_digest_step(st, n, 0, 0);

// Zero-allocation tail-recursive O(1) VS Code LSP notification method dispatch (512 calls).
local bench_dispatch_step(n: int, rep: int, acc: int) -> int =
    if rep >= 512 {
        acc
    } else {
        mid = (rep mod 4) + 1;
        ok = vsp_dispatch_method_o1(mid, 16, rep, 1);
        bench_dispatch_step(n, rep + 1, acc + (if ok > 0 { 1 } else { 0 }))
    };

bench_dispatch_o1(n: int) -> int = bench_dispatch_step(n, 0, 0);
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

fn compile_harness() -> Result<SketchBenchHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nb = fs::read_to_string(root.join("zed/tooling/sketchbook/notebook.zed"))?;
    let dm = fs::read_to_string(root.join("zed/tooling/sketchbook/dag_margin.zed"))?;
    let vp = fs::read_to_string(root.join("zed/tooling/sketchbook/vscode_proto.zed"))?;
    let src = format!("{nb}\n\n{dm}\n\n{vp}\n\n{BENCH_DRIVERS}\n");
    let mut unit = compile_source_with_mode(
        "r9_sketch_bench.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_full_build_and_margin = find_func_id(&unit, "bench_full_build_and_margin")?;
    let fn_build_nb_state = find_func_id(&unit, "bench_build_nb_state")?;
    let fn_edit_early_cutoff = find_func_id(&unit, "bench_edit_early_cutoff")?;
    let fn_lookup_digest_o1 = find_func_id(&unit, "bench_lookup_digest_o1")?;
    let fn_dispatch_o1 = find_func_id(&unit, "bench_dispatch_o1")?;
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
    Ok(SketchBenchHarness {
        jit,
        fn_full_build_and_margin,
        fn_build_nb_state,
        fn_edit_early_cutoff,
        fn_lookup_digest_o1,
        fn_dispatch_o1,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_sketch_ide_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear_preferred(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
}

fn verify_one_arg_positive(jit: &JitModule, fid: FuncId, n: usize) -> BenchRes {
    let mut ctx = RtContext::default();
    let arg_n = OwnedWord::int(i64::try_from(n)?);
    let out = jit.call_func_owned(fid, &mut ctx, &[&arg_n])?;
    let val = out.as_raw_word().as_int().ok_or("expected int")?;
    assert!(val > 0, "expected positive output for n={n}, got {val}");
    ctx.heap.release(out)?;
    ctx.heap.release(arg_n)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn verify_state_call_positive(
    jit: &JitModule,
    build_fid: FuncId,
    call_fid: FuncId,
    n: usize,
) -> BenchRes {
    let mut ctx = RtContext::default();
    let arg_n = OwnedWord::int(i64::try_from(n)?);
    let st = jit.call_func_owned(build_fid, &mut ctx, &[&arg_n])?;
    let out = jit.call_func_owned(call_fid, &mut ctx, &[&st, &arg_n])?;
    let val = out.as_raw_word().as_int().ok_or("expected int")?;
    assert!(
        val > 0,
        "expected positive state output for n={n}, got {val}"
    );
    ctx.heap.release(out)?;
    ctx.heap.release(st)?;
    ctx.heap.release(arg_n)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn run_state_bench(
    name: &'static str,
    h: &SketchBenchHarness,
    call_fid: FuncId,
    base_n: usize,
) -> Result<ScalingReport, BenchError> {
    check_scaling(
        name,
        base_n,
        6,
        |n| {
            let mut ctx = RtContext::default();
            let arg_n = OwnedWord::int(i64::try_from(n).unwrap_or(0));
            let state = h
                .jit
                .call_func_owned(h.fn_build_nb_state, &mut ctx, &[&arg_n])
                .ok();
            RefCell::new(NbStateFixture { ctx, state, arg_n })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let NbStateFixture { ctx, state, arg_n } = &mut *g;
            let Some(st_ref) = state.as_ref() else {
                return black_box(-1);
            };
            let live_before = ctx.heap.live_objects();
            let out = h
                .jit
                .call_func_owned(call_fid, ctx, &[black_box(st_ref), black_box(arg_n)])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), live_before);
            black_box(val)
        },
    )
}

#[test]
fn r9_sketch_ide_pmu_linear_and_early_cutoff_scaling() -> BenchRes {
    let h = compile_harness()?;
    verify_one_arg_positive(&h.jit, h.fn_full_build_and_margin, 128)?;
    verify_state_call_positive(&h.jit, h.fn_build_nb_state, h.fn_edit_early_cutoff, 128)?;
    verify_state_call_positive(&h.jit, h.fn_build_nb_state, h.fn_lookup_digest_o1, 256)?;
    verify_one_arg_positive(&h.jit, h.fn_dispatch_o1, 256)?;

    // 1. O(V + E) full notebook topo build + eval + visual DAG margin layout (`128 -> 1,024`).
    let lin_rep = check_scaling(
        "r9_sketch_notebook_and_margin_linear_128_to_1024",
        128,
        5,
        |n| RefCell::new((i64::try_from(n).unwrap_or(0), RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h
                .jit
                .call_func_owned(h.fn_full_build_and_margin, ctx, &[black_box(&arg)])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_linear_preferred(&lin_rep)?;

    // 2. O(1) sublinear single-cell edit early-cutoff recomputation (`128 -> 1,024`, `<= 1.5x`).
    let cut_rep = run_state_bench(
        "r9_sketch_cell_edit_early_cutoff_o1_128_to_1024",
        &h,
        h.fn_edit_early_cutoff,
        128,
    )?;
    log_report(&cut_rep);
    cut_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 3. O(1) zero-allocation cell digest lookup (`256 -> 2,048`, `ExpectZero`, `<= 1.5x`).
    let dig_rep = run_state_bench(
        "r9_sketch_cell_digest_lookup_o1_256_to_2048",
        &h,
        h.fn_lookup_digest_o1,
        256,
    )?;
    log_report(&dig_rep);
    dig_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    dig_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 4. O(1) zero-allocation VS Code protocol dispatch (`256 -> 2,048`, `ExpectZero`, `<= 1.5x`).
    let dsp_rep = check_scaling(
        "r9_sketch_vscode_dispatch_o1_256_to_2048",
        256,
        6,
        |n| RefCell::new((i64::try_from(n).unwrap_or(0), RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = h
                .jit
                .call_func_owned(h.fn_dispatch_o1, ctx, &[black_box(&arg)])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!(val > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    log_report(&dsp_rep);
    dsp_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    dsp_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_sketch_ide_negative_controls_fail_closed() -> BenchRes {
    let quad_err = check_scaling(
        "r9_sketch_neg_quadratic",
        64,
        6,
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
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_err = check_scaling(
        "r9_sketch_neg_expect_zero",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?
    .assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        alloc_err,
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub_err = check_scaling(
        "r9_sketch_neg_sublinear_rejects_linear",
        2_048,
        6,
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
    )?
    .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(matches!(
        sub_err,
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
