#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R9-01b/doc-cover`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Compiles the real pure-Zed `zed/tooling/doc_cover*.zed` modules to native
//! Cranelift JIT machine code outside `check_scaling`, then verifies:
//! 1. `O(N)` doc-directive checking + balanced Markdown rendering (`64 -> 512`, `MustAllocate`)
//! 2. `O(N)` branch/region/line/failure-exit coverage aggregation (`256 -> 2,048`, `MustAllocate`)
//! 3. `O(N)` `H1`–`H13` mutant generation + suppression-hash scoring (`128 -> 1,024`, `MustAllocate`)
//! 4. `O(N)` delta-debugging list shrinking (`128 -> 1,024`, `MustAllocate`)
//! 5. `O(1)` alpha-ZIR-hash verdict-table lookup over `1,024 -> 8,192` pre-built
//!    entries (`<= 1.5x` work AND `0 -> 0 B` `BytesExpectation::ExpectZero`)
//! 6. Explicit negative controls (`WorkLimitExceeded` quadratic without `?` and
//!    `UnexpectedAllocation` under `ExpectZero`).

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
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
    let mut unit = compile_source(tag, &full, CompileConfig::default())?;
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

fn run_i64_entry(jit: &JitModule, entry: FuncId, n: i64) -> i64 {
    let mut ctx = RtContext::default();
    let arg = OwnedWord::int(n);
    let res = jit.call_func_owned(entry, &mut ctx, &[&arg]);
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
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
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
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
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
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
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
        "r9_dc_shrink_ddmin_128_to_1024",
        128,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r9_doc_cover_alpha_zir_cache_o1_zero_alloc_scaling() -> BenchRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let src = fs::read_to_string(root.join("zed/tooling/doc_cover/verdict_cache.zed"))?;
    let mut full = src;
    full.push_str(
        r#"
setup_keys(n: int) -> [int] = verdict_flat_table_build(n * 2, n)[0];
setup_vals(n: int) -> [int] = verdict_flat_table_build(n * 2, n)[1];
main(keys: [int], vals: [int], mask: int, count: int) -> int =
    verdict_cache_bench_o1_probe(keys, vals, mask, count);
"#,
    );
    let mut unit = compile_source("bench_dc_cache_o1.zed", &full, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "cache O(1) compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let sym_k = unit
        .interner
        .get("setup_keys")
        .ok_or("missing setup_keys")?;
    let sym_v = unit
        .interner
        .get("setup_vals")
        .ok_or("missing setup_vals")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fn_probe = res.residual_module.entry.ok_or("missing probe entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    struct PrebuiltTable {
        ctx: RtContext,
        keys: Option<OwnedWord>,
        vals: Option<OwnedWord>,
        mask: i64,
        count: i64,
        live_before: u64,
    }

    impl Drop for PrebuiltTable {
        fn drop(&mut self) {
            if let Some(k) = self.keys.take() {
                let _ = self.ctx.heap.release(k);
            }
            if let Some(v) = self.vals.take() {
                let _ = self.ctx.heap.release(v);
            }
            assert_eq!(self.ctx.heap.live_objects(), 0);
        }
    }

    let rep = check_scaling_fresh(
        "r9_dc_alpha_zir_cache_o1_1024_to_8192",
        1_024,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let keys = jit
                .call_by_name_owned(sym_k, &mut ctx, &[&n_arg])
                .ok()
                .unwrap_or_else(|| OwnedWord::int(0));
            let vals = jit
                .call_by_name_owned(sym_v, &mut ctx, &[&n_arg])
                .ok()
                .unwrap_or_else(|| OwnedWord::int(0));
            let live_before = ctx.heap.live_objects();
            PrebuiltTable {
                ctx,
                keys: Some(keys),
                vals: Some(vals),
                mask: (n as i64) * 2 - 1,
                count: n as i64,
                live_before,
            }
        },
        |mut tbl| {
            let m_arg = OwnedWord::int(tbl.mask);
            let c_arg = OwnedWord::int(tbl.count);
            let v = if let (Some(k_ref), Some(v_ref)) = (tbl.keys.as_ref(), tbl.vals.as_ref()) {
                let r =
                    jit.call_func_owned(fn_probe, &mut tbl.ctx, &[k_ref, v_ref, &m_arg, &c_arg]);
                assert!(r.is_ok(), "O(1) cache probe failed: {r:?}");
                r.ok().and_then(|w| w.as_int()).unwrap_or(0)
            } else {
                0
            };
            assert!(v > 0, "O(1) cache probe returned non-positive checksum {v}");
            assert_eq!(tbl.ctx.heap.live_objects(), tbl.live_before);
            (tbl, black_box(v))
        },
    )?;
    eprintln!(
        "[r9_doc_cover_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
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
