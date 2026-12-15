#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R9-01b/doc-cover`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the real pure-Zed `zed/tooling/doc_cover*.zed` modules to native
//! Cranelift JIT machine code outside `check_scaling`, then verifies:
//! 1. `O(N)` doc-directive checking + balanced Markdown rendering (`64 -> 512`, `MustAllocate`)
//! 2. `O(N)` branch/region/line/failure-exit coverage aggregation (`256 -> 2,048`, `MustAllocate`)
//! 3. `O(N)` `H1`–`H13` mutant generation + suppression-hash scoring (`128 -> 1,024`, `MustAllocate`)
//! 4. `O(N)` delta-debugging list shrinking (`shrink_list_sum_gt` & `shrink_list_by`)
//! 5. `O(log N)` production `VerdictCache` lookup (`verdict_cache_lookup`, 256 calls)
//!    over `1,024 -> 8,192` pre-built entries (`<= 2.0x` work, `MustAllocate` `<= 1.5x` bytes)
//!    plus colliding-digest negative control proving `bucket_find_exact` exceeds `2.0x`
//! 6. Explicit negative controls (`WorkLimitExceeded` quadratic without `?` and
//!    `UnexpectedAllocation` under `ExpectZero`).

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const DOC_COVER_MODULES: [&str; 5] = [
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
];

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in DOC_COVER_MODULES {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_entry_jit(
    tag: &str,
    mod_src: &str,
    entry_src: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut full = String::with_capacity(mod_src.len() + entry_src.len() + 2);
    full.push_str(mod_src);
    full.push('\n');
    full.push_str(entry_src);
    let mut unit =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, entry))
}

fn assert_linear_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_doc_cover_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x >= hard cap {:.1}x",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", rep.name))?;
    assert!(
        br < HARD_LIMIT_RATIO,
        "{}: bytes {:.2}x >= hard cap {:.1}x",
        rep.name,
        br,
        HARD_LIMIT_RATIO
    );
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{}: work {:.2}x > preferred {:.1}x",
            rep.name,
            rep.work_ratio,
            PREFERRED_RATIO
        );
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn run_i64_entry_with_ctx(jit: &JitModule, entry: FuncId, cell: &RefCell<(i64, RtContext)>) -> i64 {
    let mut g = cell.borrow_mut();
    let (n, ctx) = &mut *g;
    let arg = OwnedWord::int(*n);
    let res = jit.call_func_owned(entry, ctx, &[&arg]);
    assert!(res.is_ok(), "JIT call failed: {res:?}");
    let val = res.ok().and_then(|v| v.as_int()).unwrap_or(0);
    assert!(
        val > 0,
        "benchmark driver returned non-positive sentinel {val}"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    black_box(val)
}

#[test]
fn r9_doc_cover_doc_directives_and_render_linear_scaling() -> BenchRes {
    let combined = load_combined_source()?;
    let (jit, entry) = compile_entry_jit(
        "bench_dc_doc.zed",
        &combined,
        "main(n: int) -> int = doc_cover_bench_doc_pipeline(n);\n",
    )?;
    let rep = check_scaling(
        "r9_dc_doc_directives_render_64_to_512",
        64,
        5,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| run_i64_entry_with_ctx(&jit, entry, cell),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r9_doc_cover_coverage_aggregate_linear_scaling() -> BenchRes {
    let combined = load_combined_source()?;
    let (jit, entry) = compile_entry_jit(
        "bench_dc_cover.zed",
        &combined,
        "main(n: int) -> int = doc_cover_bench_cover_aggregate(n);\n",
    )?;
    let rep = check_scaling(
        "r9_dc_cover_aggregate_256_to_2048",
        256,
        5,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| run_i64_entry_with_ctx(&jit, entry, cell),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r9_doc_cover_mutate_h1_h13_and_score_linear_scaling() -> BenchRes {
    let combined = load_combined_source()?;
    let (jit, entry) = compile_entry_jit(
        "bench_dc_mutate.zed",
        &combined,
        "main(n: int) -> int = doc_cover_bench_mutate_pipeline(n);\n",
    )?;
    let rep = check_scaling(
        "r9_dc_mutate_h1_h13_128_to_1024",
        128,
        5,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| run_i64_entry_with_ctx(&jit, entry, cell),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r9_doc_cover_shrink_ddmin_linear_scaling() -> BenchRes {
    let combined = load_combined_source()?;
    let (jit, entry) = compile_entry_jit(
        "bench_dc_shrink.zed",
        &combined,
        "main(n: int) -> int = doc_cover_bench_shrink_ddmin(n);\n",
    )?;
    let rep = check_scaling(
        "r9_dc_shrink_ddmin_1024_to_8192",
        1024,
        5,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| run_i64_entry_with_ctx(&jit, entry, cell),
    )?;
    assert_linear_alloc(&rep)
}

const SHRINK_BY_DRIVER: &str = r#"
local count_ge10(xs: [int]) -> int = loop {
    initial i = 0; initial .c = 0;
    while i < xs.len;
    c' = c + (if (xs[i] else #outOfBounds -> 0) >= 10 { 1 } else { 0 });
    i' = i + 1;
}.c;
setup_shrink_list(n: int) -> [int] = loop {
    initial i = 0; initial .out = [];
    while i < n;
    out' = out.push(if (i mod 2) == 0 { 12 } else { 3 });
    i' = i + 1;
}.out;
main(xs: [int]) -> int = {
    r = shrink_list_by(xs, ys -> count_ge10(ys) >= 2);
    r.minimal.len * 100 + r.steps + 1
};
"#;

struct ShrinkFx {
    ctx: RtContext,
    xs: Option<OwnedWord>,
    live_before: u64,
}

impl Drop for ShrinkFx {
    fn drop(&mut self) {
        if let Some(w) = self.xs.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn r9_doc_cover_shrink_list_by_linear_scaling() -> BenchRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut full = fs::read_to_string(root.join("zed/tooling/doc_cover/test_shrink.zed"))?;
    full.push_str(SHRINK_BY_DRIVER);
    let mut unit = compile_source_with_mode(
        "bench_dc_shrink_by.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "shrink_list_by compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let sym_setup = unit
        .interner
        .get("setup_shrink_list")
        .ok_or("missing setup_shrink_list")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fn_main = res.residual_module.entry.ok_or("missing main entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let rep = check_scaling_fresh(
        "r9_dc_shrink_list_by_2048_to_16384",
        2048,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let xs = jit.call_by_name_owned(sym_setup, &mut ctx, &[&n_arg]).ok();
            let live_before = ctx.heap.live_objects();
            ShrinkFx {
                ctx,
                xs,
                live_before,
            }
        },
        |mut fx| {
            let v = if let Some(xs_ref) = fx.xs.as_ref() {
                let r = jit.call_func_owned(fn_main, &mut fx.ctx, &[xs_ref]);
                assert!(r.is_ok(), "shrink_list_by failed: {r:?}");
                r.ok().and_then(|w| w.as_int()).unwrap_or(0)
            } else {
                0
            };
            assert!(v > 0);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
            (fx, black_box(v))
        },
    )?;
    assert_linear_alloc(&rep)
}

fn run_verdict_cache_lookup_bench(
    jit: &JitModule,
    sym_build: zed_intern::SymId,
    fn_lookup: FuncId,
    name: &str,
    base_n: usize,
    collide: bool,
) -> Result<ScalingReport, Box<dyn Error>> {
    struct PrebuiltCache {
        ctx: RtContext,
        cache: Option<OwnedWord>,
        count: i64,
        live_before: u64,
    }
    impl Drop for PrebuiltCache {
        fn drop(&mut self) {
            if let Some(c) = self.cache.take() {
                let _ = self.ctx.heap.release(c);
            }
            assert_eq!(self.ctx.heap.live_objects(), 0);
        }
    }
    let col_word = OwnedWord::bool(collide);
    Ok(check_scaling_fresh(
        name,
        base_n,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let cache = jit
                .call_by_name_owned(sym_build, &mut ctx, &[&n_arg, &col_word])
                .ok();
            let live_before = ctx.heap.live_objects();
            PrebuiltCache {
                ctx,
                cache,
                count: n as i64,
                live_before,
            }
        },
        |mut tbl| {
            let c_arg = OwnedWord::int(tbl.count);
            let v = if let Some(c_ref) = tbl.cache.as_ref() {
                let r = jit.call_func_owned(fn_lookup, &mut tbl.ctx, &[c_ref, &c_arg, &col_word]);
                assert!(r.is_ok(), "production verdict cache lookup failed: {r:?}");
                r.ok().and_then(|w| w.as_int()).unwrap_or(0)
            } else {
                0
            };
            assert!(
                v > 0,
                "production lookup returned non-positive checksum {v}"
            );
            assert_eq!(tbl.ctx.heap.live_objects(), tbl.live_before);
            (tbl, black_box(v))
        },
    )?)
}

#[test]
fn r9_doc_cover_alpha_zir_cache_production_lookup_scaling() -> BenchRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut full = fs::read_to_string(root.join("zed/tooling/doc_cover/verdict_cache.zed"))?;
    full.push_str(
        r#"
setup_cache(n: int, collide: bool) -> VerdictCache = verdict_cache_bench_build(n, collide);
main(c: VerdictCache, count: int, collide: bool) -> int =
    verdict_cache_bench_lookup(c, count, collide);
"#,
    );
    let mut unit = compile_source_with_mode(
        "bench_dc_cache_prod.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "cache prod compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let sym_build = unit
        .interner
        .get("setup_cache")
        .ok_or("missing setup_cache")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fn_lookup = res.residual_module.entry.ok_or("missing lookup entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let rep = run_verdict_cache_lookup_bench(
        &jit,
        sym_build,
        fn_lookup,
        "r9_dc_prod_verdict_cache_lookup_1024_to_8192",
        1_024,
        false,
    )?;
    eprintln!(
        "[r9_doc_cover_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 1.5, "prod verdict lookup bytes {br:.2}x > 1.5x");

    let neg = run_verdict_cache_lookup_bench(
        &jit,
        sym_build,
        fn_lookup,
        "neg_ctrl_verdict_cache_colliding_bucket_64_to_512",
        64,
        true,
    )?;
    assert!(
        matches!(
            neg.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "colliding bucket scan must exceed 2.0x, got {:.2}x",
        neg.work_ratio
    );
    Ok(())
}

#[test]
fn r9_doc_cover_negative_controls_fail_as_required() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_doc_cover",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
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
        "neg_ctrl_alloc_under_expect_zero_r9_doc_cover",
        64,
        5,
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
    Ok(())
}
