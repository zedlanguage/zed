//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for the self-hosted
//! Rust-vs-Zed post-bootstrap parity inventory
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles `zed/bootstrap_full/inventory.zed` via Cranelift JIT once outside all
//! measured closures and pre-allocates BOTH the `128 -> 1,024` `InvModuleEntry` ledgers
//! AND the `1,024 -> 8,192` module-hash lookup tables on `RtHeap` (`live_objects() == 0`
//! verified in `Drop` and per-call checks, zero setup/teardown noise inside measured
//! closures, zero interior mutability):
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) pure-Zed
//!    22-crate parity ledger audit sweep (`128 -> 1,024` modules);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) live Rust
//!    Markdown manifest parse and duplicate/path validation sweep (`256 -> 2,048` rows);
//! 3. Constant `O(1)` (`<= 1.5x`, strict `ExpectZero` `0 -> 0 B`) pure-Zed module-hash
//!    lookup on pre-allocated `1,024 -> 8,192`-entry flat tables;
//! 4. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under
//!    `ExpectZero` (`UnexpectedAllocation`), and linear pure-Zed full scan under
//!    `Sublinear` all fail deterministically.

#![forbid(unsafe_code)]

#[path = "support/r9_inventory_ledger.rs"]
mod ledger;

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const BENCH_WRAPPERS: &str = r#"
inv_build_keys(cap: int, count: int) -> [int] = inv_hash_table_build(cap, count)[0];
inv_build_vals(cap: int, count: int) -> [int] = inv_hash_table_build(cap, count)[1];
main() -> int = 0;
"#;

struct CompiledHarness {
    jit: JitModule,
    fn_build_entries: FuncId,
    fn_audit_entries: FuncId,
    fn_o1_batch: FuncId,
    fn_linear_neg: FuncId,
    fn_build_keys: FuncId,
    fn_build_vals: FuncId,
}

struct OwnedEntriesFixture {
    ctx: RtContext,
    entries: Option<OwnedWord>,
    live_baseline: u64,
}

impl Drop for OwnedEntriesFixture {
    fn drop(&mut self) {
        if let Some(w) = self.entries.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "OwnedEntriesFixture leaked RtHeap objects"
        );
    }
}

struct OwnedTableFixture {
    ctx: RtContext,
    keys: Option<OwnedWord>,
    vals: Option<OwnedWord>,
    mask: i64,
    count: i64,
    live_baseline: u64,
}

impl Drop for OwnedTableFixture {
    fn drop(&mut self) {
        for w in [self.vals.take(), self.keys.take()].into_iter().flatten() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "OwnedTableFixture leaked RtHeap objects"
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
    let inv_src = fs::read_to_string(root.join("zed/bootstrap_full/inventory.zed"))?;
    let src = format!("{inv_src}\n\n{BENCH_WRAPPERS}\n");
    let mut unit = compile_source_with_mode(
        "r9_inventory_bench.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_build_entries = find_func_id(&unit, "inv_build_entries")?;
    let fn_audit_entries = find_func_id(&unit, "inv_bench_audit_entries")?;
    let fn_o1_batch = find_func_id(&unit, "inv_bench_o1_lookup_batch")?;
    let fn_linear_neg = find_func_id(&unit, "inv_bench_linear_scan_neg")?;
    let fn_build_keys = find_func_id(&unit, "inv_build_keys")?;
    let fn_build_vals = find_func_id(&unit, "inv_build_vals")?;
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
        fn_build_entries,
        fn_audit_entries,
        fn_o1_batch,
        fn_linear_neg,
        fn_build_keys,
        fn_build_vals,
    })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_rust_zed_inventory_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn make_table_fixture(h: &CompiledHarness, count: usize) -> OwnedTableFixture {
    let cap = (count * 2).next_power_of_two() as i64;
    let cnt = count as i64;
    let cap_w = OwnedWord::int(cap);
    let cnt_w = OwnedWord::int(cnt);
    let mut ctx = RtContext::default();
    let keys = h
        .jit
        .call_func_owned(h.fn_build_keys, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let vals = h
        .jit
        .call_func_owned(h.fn_build_vals, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let live_baseline = ctx.heap.live_objects();
    assert!(
        keys.is_some() && vals.is_some() && live_baseline > 0,
        "table fixture init failed"
    );
    OwnedTableFixture {
        ctx,
        keys,
        vals,
        mask: cap - 1,
        count: cnt,
        live_baseline,
    }
}

fn make_entries_fixture(h: &CompiledHarness, count: usize) -> OwnedEntriesFixture {
    let cnt_w = OwnedWord::int(count as i64);
    let mut ctx = RtContext::default();
    let entries = h
        .jit
        .call_func_owned(h.fn_build_entries, &mut ctx, &[&cnt_w])
        .ok();
    let live_baseline = ctx.heap.live_objects();
    assert!(
        entries.is_some() && live_baseline > 0,
        "entries fixture init failed"
    );
    OwnedEntriesFixture {
        ctx,
        entries,
        live_baseline,
    }
}

fn call_audit_entries(h: &CompiledHarness, fx: &mut OwnedEntriesFixture) -> i64 {
    let OwnedEntriesFixture {
        ctx,
        entries,
        live_baseline,
    } = fx;
    let val = if let Some(es) = entries.as_ref() {
        let out = h.jit.call_func_owned(h.fn_audit_entries, ctx, &[es]).ok();
        let v = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
        if let Some(w) = out {
            let _ = ctx.heap.release(w);
        }
        v
    } else {
        -1
    };
    assert!(val > 0, "expected positive audit sum, got {val}");
    assert_eq!(ctx.heap.live_objects(), *live_baseline);
    black_box(val)
}

fn call_o1_lookup(h: &CompiledHarness, fx: &mut OwnedTableFixture) -> i64 {
    let OwnedTableFixture {
        ctx,
        keys,
        vals,
        mask,
        count,
        live_baseline,
    } = fx;
    let val = if let (Some(k), Some(v)) = (keys.as_ref(), vals.as_ref()) {
        let mask_w = OwnedWord::int(*mask);
        let cnt_w = OwnedWord::int(*count);
        let out = h
            .jit
            .call_func_owned(h.fn_o1_batch, ctx, &[k, v, &mask_w, &cnt_w])
            .ok();
        let res = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
        if let Some(w) = out {
            let _ = ctx.heap.release(w);
        }
        res
    } else {
        -1
    };
    assert!(val > 0, "expected positive O(1) lookup sum, got {val}");
    assert_eq!(ctx.heap.live_objects(), *live_baseline);
    black_box(val)
}

fn bench_linear_sweeps(h: &CompiledHarness) -> BenchRes {
    let mut es_small = make_entries_fixture(h, 128);
    let mut es_large = make_entries_fixture(h, 1024);
    let r_zed = check_scaling(
        "r9_inventory_zed_audit_sweep_128_to_1024",
        128,
        8,
        |n| n == 128,
        |&is_small| {
            let fx = if is_small {
                &mut es_small
            } else {
                &mut es_large
            };
            call_audit_entries(h, fx)
        },
    )?;
    assert_linear(&r_zed, BytesExpectation::MustAllocate)?;

    let build_ledger_md = |n: usize| -> String {
        let mut s = String::with_capacity(n * 96 + 256);
        s.push_str("### 22-Crate Parity Rollup\n");
        s.push_str("| Crate | Files | LOC | Parity | Sealed | Inflight | Host | Target |\n");
        s.push_str("| --- | --- | --- | --- | --- | --- | --- | --- |\n");
        let total_loc: usize = (0..n).map(|i| 100 + (i % 300)).sum();
        s.push_str(&format!(
            "| `zed-check` | {n} | {total_loc} | {n} | 0 | 0 | 0 | `zed/compiler/check.zed` |\n"
        ));
        s.push_str("## 4. Tracked In-Flight Prefixes\n");
        s.push_str("| Prefix | Owner | Status | Notes |\n| --- | --- | --- | --- |\n");
        s.push_str("| `crates/zed-check/src/inflight/` | `ring` | `open` | `ok` |\n");
        s.push_str("## 5. Exhaustive Mechanical Manifest\n");
        s.push_str("| Crate | Path | LOC | Class | Target | Status |\n| --- | --- | --- | --- | --- | --- |\n");
        for i in 0..n {
            s.push_str(&format!(
                "| `zed-check` | `crates/zed-check/src/m_{i:04}.rs` | {} | `PARITY_COMPLETE_R8_01` | `zed/compiler/check.zed` | `R8-01/sealed` |\n",
                100 + (i % 300)
            ));
        }
        s
    };
    let check_256 = ledger::parse_parity_ledger(&build_ledger_md(256))?;
    assert_eq!(check_256.manifest.len(), 256);
    assert_eq!(check_256.rollups.len(), 1);
    let r0 = check_256.rollups.get("zed-check").ok_or("missing rollup")?;
    assert_eq!(
        (r0.files, r0.parity, r0.sealed, r0.inflight, r0.host_only),
        (256, 256, 0, 0, 0)
    );
    assert!(r0.loc > 0);
    let m0 = &check_256.manifest[0];
    assert_eq!(
        (m0.crate_name.as_str(), m0.class_name.as_str()),
        ("zed-check", "PARITY_COMPLETE_R8_01")
    );
    assert!(m0.loc > 0 && !m0.target.is_empty() && !m0.path.is_empty());
    assert!(
        check_256
            .inflight_prefixes
            .iter()
            .any(|p| ledger::prefix_covers("crates/zed-check/src/inflight/a.rs", p))
    );
    let r_md = check_scaling(
        "r9_inventory_rust_ledger_parse_256_to_2048",
        256,
        8,
        build_ledger_md,
        |md| {
            let parsed = ledger::parse_parity_ledger(md);
            let cnt = parsed.as_ref().map_or(0, |l| l.manifest.len());
            black_box(cnt)
        },
    )?;
    assert_linear(&r_md, BytesExpectation::MustAllocate)
}

fn bench_o1_and_sublinear_neg(h: &CompiledHarness) -> BenchRes {
    let mut fx_small = make_table_fixture(h, 1024);
    let mut fx_large = make_table_fixture(h, 8192);
    let r_o1 = check_scaling(
        "r9_inventory_o1_module_hash_lookup_1024_to_8192",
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

    let neg_sub = check_scaling(
        "neg_ctrl_linear_scan_under_sublinear_r9_inventory",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small {
                &mut fx_small
            } else {
                &mut fx_large
            };
            let val = if let Some(k) = fx.keys.as_ref() {
                let out = h
                    .jit
                    .call_func_owned(h.fn_linear_neg, &mut fx.ctx, &[k])
                    .ok();
                let res = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
                if let Some(w) = out {
                    let _ = fx.ctx.heap.release(w);
                }
                res
            } else {
                -1
            };
            assert!(val > 0, "expected positive linear scan sum, got {val}");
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
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_inventory",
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
        "neg_ctrl_alloc_under_expect_zero_r9_inventory",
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
    eprintln!("[r9_rust_zed_inventory_scaling] all 3 negative controls PASS");
    Ok(())
}

#[test]
fn r9_rust_zed_inventory_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_linear_sweeps(&h)?;
    bench_o1_and_sublinear_neg(&h)?;
    verify_negative_controls()
}
