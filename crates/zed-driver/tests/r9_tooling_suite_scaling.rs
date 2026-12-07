//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01b/tooling-suite`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles ALL 21 self-hosted `R9-01b` pure-Zed modules via Cranelift JIT once outside
//! all measured closures, pre-allocating `1,024 -> 8,192` alpha-ZIR verdict cache and
//! clean-merge lookup tables on `RtHeap` (`live_objects() == 0` verified in `Drop` and per-call
//! leak checks, zero interior mutability):
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) unified tooling
//!    regression sweep (script lex/scan + doc-directive check/Markdown + alpha-ZIR verdict-cache
//!    build + 3-way semantic merge across `64 -> 512` items);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) live Rust
//!    canonical formatter (`format_source_verified` across `64 -> 512` declarations);
//! 3. Constant `O(1)` (`<= 1.5x`, strict `ExpectZero` `0 -> 0 B`) combined alpha-ZIR verdict
//!    cache + clean-merge table lookup on pre-built `1,024 -> 8,192`-entry flat tables;
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under `ExpectZero`
//!    (`UnexpectedAllocation`), and linear pure-Zed full scan under `Sublinear` all fail.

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
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source, format_source_verified};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const ALL_R9_01B_MODULES: &[&str] = &[
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/session.zed",
    "zed/tooling/repl.zed",
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
    "zed/tooling/sketchbook/notebook.zed",
    "zed/tooling/sketchbook/dag_margin.zed",
    "zed/tooling/sketchbook/live_doc.zed",
    "zed/tooling/sketchbook/vscode_proto.zed",
    "zed/tooling/sketchbook.zed",
    "zed/tooling/live_debug/timeline.zed",
    "zed/tooling/live_debug/replay_edit.zed",
    "zed/tooling/live_debug/provenance.zed",
    "zed/tooling/live_debug/nan_origin.zed",
    "zed/tooling/live_debug.zed",
    "zed/tooling/tooling_tests/merge_driver.zed",
    "zed/tooling/tooling_tests/cross_compose.zed",
    "zed/tooling/tooling_tests.zed",
];

const BENCH_WRAPPERS: &str = r#"
ts_build_vc_keys(cap: int, count: int) -> [int] = verdict_flat_table_build(cap, count)[0];
ts_build_vc_vals(cap: int, count: int) -> [int] = verdict_flat_table_build(cap, count)[1];
ts_build_md_keys(cap: int, count: int) -> [int] = md_clean_table_build(cap, count)[0];
ts_build_md_vals(cap: int, count: int) -> [int] = md_clean_table_build(cap, count)[1];
main() -> int = 0;
"#;

struct CompiledHarness {
    jit: JitModule,
    fn_sweep_linear: FuncId,
    fn_o1_lookup: FuncId,
    fn_linear_neg: FuncId,
    fn_vc_keys: FuncId,
    fn_vc_vals: FuncId,
    fn_md_keys: FuncId,
    fn_md_vals: FuncId,
}

struct OwnedLookupFixture {
    ctx: RtContext,
    vc_keys: Option<OwnedWord>,
    vc_vals: Option<OwnedWord>,
    md_keys: Option<OwnedWord>,
    md_vals: Option<OwnedWord>,
    mask: i64,
    count: i64,
    live_baseline: u64,
}

impl Drop for OwnedLookupFixture {
    fn drop(&mut self) {
        for w in [
            self.md_vals.take(),
            self.md_keys.take(),
            self.vc_vals.take(),
            self.vc_keys.take(),
        ]
        .into_iter()
        .flatten()
        {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "OwnedLookupFixture leaked RtHeap objects"
        );
    }
}

fn find_func_id(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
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
    let mut src = String::new();
    for &rel in ALL_R9_01B_MODULES {
        src.push_str(&fs::read_to_string(root.join(rel))?);
        src.push('\n');
    }
    src.push_str(BENCH_WRAPPERS);
    let mut unit = compile_source("r9_tooling_suite_bench.zed", &src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_sweep_linear = find_func_id(&unit, "ts_bench_unified_sweep_linear")?;
    let fn_o1_lookup = find_func_id(&unit, "ts_bench_o1_cache_and_merge_lookup")?;
    let fn_linear_neg = find_func_id(&unit, "ts_bench_linear_scan_neg")?;
    let fn_vc_keys = find_func_id(&unit, "ts_build_vc_keys")?;
    let fn_vc_vals = find_func_id(&unit, "ts_build_vc_vals")?;
    let fn_md_keys = find_func_id(&unit, "ts_build_md_keys")?;
    let fn_md_vals = find_func_id(&unit, "ts_build_md_vals")?;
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
        fn_sweep_linear,
        fn_o1_lookup,
        fn_linear_neg,
        fn_vc_keys,
        fn_vc_vals,
        fn_md_keys,
        fn_md_vals,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_tooling_suite_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn make_lookup_fixture(h: &CompiledHarness, count: usize) -> OwnedLookupFixture {
    let cap = (count * 2).next_power_of_two() as i64;
    let cnt = count as i64;
    let cap_w = OwnedWord::int(cap);
    let cnt_w = OwnedWord::int(cnt);
    let mut ctx = RtContext::default();
    let vc_keys = h
        .jit
        .call_func_owned(h.fn_vc_keys, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let vc_vals = h
        .jit
        .call_func_owned(h.fn_vc_vals, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let md_keys = h
        .jit
        .call_func_owned(h.fn_md_keys, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let md_vals = h
        .jit
        .call_func_owned(h.fn_md_vals, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let live_baseline = ctx.heap.live_objects();
    assert!(
        vc_keys.is_some()
            && vc_vals.is_some()
            && md_keys.is_some()
            && md_vals.is_some()
            && live_baseline > 0,
        "lookup fixture init failed"
    );
    OwnedLookupFixture {
        ctx,
        vc_keys,
        vc_vals,
        md_keys,
        md_vals,
        mask: cap - 1,
        count: cnt,
        live_baseline,
    }
}

fn call_o1_lookup(h: &CompiledHarness, fx: &mut OwnedLookupFixture) -> i64 {
    let OwnedLookupFixture {
        ctx,
        vc_keys,
        vc_vals,
        md_keys,
        md_vals,
        mask,
        count,
        live_baseline,
    } = fx;
    let (Some(vk), Some(vv), Some(mk), Some(mv)) = (
        vc_keys.as_ref(),
        vc_vals.as_ref(),
        md_keys.as_ref(),
        md_vals.as_ref(),
    ) else {
        return black_box(-1);
    };
    let mask_w = OwnedWord::int(*mask);
    let cnt_w = OwnedWord::int(*count);
    let out = h
        .jit
        .call_func_owned(
            h.fn_o1_lookup,
            ctx,
            &[vk, vv, &mask_w, &cnt_w, mk, mv, &mask_w, &cnt_w],
        )
        .ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(val > 0, "expected positive O(1) lookup sum, got {val}");
    assert_eq!(ctx.heap.live_objects(), *live_baseline);
    black_box(val)
}

fn bench_linear_workloads(h: &CompiledHarness) -> BenchRes {
    let mut ctx = RtContext::default();
    let r_sweep = check_scaling(
        "r9_tooling_suite_unified_sweep_64_to_512",
        64,
        8,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(n);
            let out = h
                .jit
                .call_func_owned(h.fn_sweep_linear, &mut ctx, &[&arg])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert!(val > 0, "expected positive sweep sum, got {val}");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_linear(&r_sweep, BytesExpectation::MustAllocate)?;

    let r_fmt = check_scaling(
        "r9_tooling_suite_canon_fmt_64_to_512",
        64,
        8,
        |n| {
            let mut s = String::with_capacity(n * 42);
            for i in 0..n {
                s.push_str(&format!("f_{i}(x:int)->int = x+{};\n", (i % 97) + 1));
            }
            s
        },
        |src| {
            let out = format_source_verified("bench_fmt.zed", src);
            assert!(out.is_ok(), "format_source_verified failed");
            black_box(out.map(|o| o.formatted.len()).unwrap_or(0))
        },
    )?;
    assert_linear(&r_fmt, BytesExpectation::MustAllocate)
}

fn bench_o1_and_sublinear_neg(h: &CompiledHarness) -> BenchRes {
    let mut fx_small = make_lookup_fixture(h, 1024);
    let mut fx_large = make_lookup_fixture(h, 8192);
    let r_o1 = check_scaling(
        "r9_tooling_suite_o1_verdict_and_merge_lookup_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            call_o1_lookup(h, fx)
        },
    )?;
    assert_sublinear(&r_o1, 1.5, BytesExpectation::ExpectZero)?;
    assert_eq!(r_o1.bytes_small, 0);
    assert_eq!(r_o1.bytes_large, 0);

    // Negative control 3: pure-Zed O(N) linear scan rejected under Sublinear { max_ratio: 1.5 }.
    let neg_sub = check_scaling(
        "neg_ctrl_linear_scan_under_sublinear_r9_tooling_suite",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            let Some(vk) = fx.vc_keys.as_ref() else {
                return black_box(-1);
            };
            let out = h
                .jit
                .call_func_owned(h.fn_linear_neg, &mut fx.ctx, &[vk])
                .ok();
            let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
            if let Some(w) = out {
                let _ = fx.ctx.heap.release(w);
            }
            assert!(val > 0);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_baseline);
            black_box(val)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    // Negative control 1: quadratic work rejected (`WorkLimitExceeded`).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_tooling_suite",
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

    // Negative control 2: allocation rejected under `ExpectZero` (`UnexpectedAllocation`).
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_tooling_suite",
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
    eprintln!("[r9_tooling_suite_scaling] all 3 negative controls PASS");
    Ok(())
}

#[test]
fn r9_tooling_suite_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_linear_workloads(&h)?;
    bench_o1_and_sublinear_neg(&h)?;
    verify_negative_controls()
}
