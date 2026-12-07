//! Pinned hardware-PMU `1x -> 8x` scaling verification for the Ring-2 ecosystem
//! conformance suite and hash-scoped `zed.pins` diamond dependency resolver
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles `zed/apps/conformance/{pins_diamond,pillars}.zed` once outside
//! all measured closures and pre-allocates all `RtHeap` and `PinFile` fixtures
//! outside measured closures (`live_objects() == 0` verified in `Drop` and
//! per-call assertions, zero setup/teardown noise inside measured closures):
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`)
//!    pure-Zed `cp_parse_pins` parser + open-addressed hash-table dedup
//!    (`128 -> 1,024` real `zed.pins` entries pre-allocated outside closures);
//! 2. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`)
//!    live Rust `PinFile::parse` + `PinFile::index` sweep (`256 -> 2,048` entries);
//! 3. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`)
//!    pure-Zed cross-pillar conformance sweep (`128 -> 1,024` iterations);
//! 4. Constant `O(1)` (`<= 1.5x`, strict `ExpectZero` `0 -> 0 B`) pure-Zed
//!    hash-scoped pin table lookup (`1,024 -> 8,192` pre-built table) AND live
//!    Rust `PinIndex::get` lookup (`1,024 -> 8,192` pre-built index);
//! 5. Three negative controls proving quadratic (`WorkLimitExceeded`),
//!    allocating under `ExpectZero` (`UnexpectedAllocation`), and linear
//!    pure-Zed scan under `Sublinear` (`WorkLimitExceeded`) all fail deterministically.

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
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_hash::{Domain, Hasher};
use zed_resolve::{PinFile, PinKind};
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const BENCH_WRAPPERS: &str = r#"
cp_build_keys(cap: int, count: int) -> [int] = cp_pin_table_build(cap, count)[0];
cp_build_vals(cap: int, count: int) -> [int] = cp_pin_table_build(cap, count)[1];
main() -> int = 0;
"#;

struct CompiledHarness {
    pins_jit: JitModule,
    pillars_jit: JitModule,
    fn_parse_pins: FuncId,
    fn_pillars_sweep: FuncId,
    fn_o1_lookup: FuncId,
    fn_linear_neg: FuncId,
    fn_build_keys: FuncId,
    fn_build_vals: FuncId,
}

struct OwnedRawFixture {
    ctx: RtContext,
    raw: Option<OwnedWord>,
    expected_count: i64,
    live_baseline: u64,
}

impl Drop for OwnedRawFixture {
    fn drop(&mut self) {
        if let Some(w) = self.raw.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedRawFixture leaked");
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
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedTableFixture leaked");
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

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_jit(name: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let mut unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{name} compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let (mod_c, rc_c) = (elab.module.clone(), elab.rc_plan.clone());
    let jit = JitModule::compile(
        &mod_c,
        &rc_c,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((unit, jit))
}

fn read_stripped(root: &Path, rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(strip_main(&fs::read_to_string(root.join(rel))?))
}

fn compile_harness() -> Result<CompiledHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let pins_src = format!(
        "{}\n\n{BENCH_WRAPPERS}\n",
        read_stripped(&root, "zed/apps/conformance/pins_diamond.zed")?
    );
    let (pins_unit, pins_jit) = compile_jit("r9_ecosys_pins_bench.zed", &pins_src)?;
    let pillars_src = format!(
        "{}\n\n{}\n\n{}\n\n{}\n\nmain() -> int = 0;\n",
        read_stripped(&root, "zed/lib/crypto.zed")?,
        read_stripped(&root, "zed/lib/net/protobuf.zed")?,
        read_stripped(&root, "zed/lib/formats/csv_tsv.zed")?,
        read_stripped(&root, "zed/apps/conformance/pillars.zed")?,
    );
    let (pillars_unit, pillars_jit) = compile_jit("r9_ecosys_pillars_bench.zed", &pillars_src)?;
    Ok(CompiledHarness {
        fn_parse_pins: find_func_id(&pins_unit, "cp_bench_parse_pins")?,
        fn_pillars_sweep: find_func_id(&pillars_unit, "cf_bench_conformance_sweep")?,
        fn_o1_lookup: find_func_id(&pins_unit, "cp_pin_table_lookup_o1")?,
        fn_linear_neg: find_func_id(&pins_unit, "cp_pin_linear_scan_neg")?,
        fn_build_keys: find_func_id(&pins_unit, "cp_build_keys")?,
        fn_build_vals: find_func_id(&pins_unit, "cp_build_vals")?,
        pins_jit,
        pillars_jit,
    })
}

fn make_raw_pins_fixture(count: usize) -> Result<OwnedRawFixture, Box<dyn Error>> {
    let (pins_text, _) = build_pins_manifest(count);
    let mut ctx = RtContext::default();
    let mut elems = Vec::with_capacity(pins_text.len());
    for &b in pins_text.as_bytes() {
        elems.push(OwnedWord::int(i64::from(b)));
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    let live_baseline = ctx.heap.live_objects();
    assert!(live_baseline > 0, "raw pins fixture init failed");
    Ok(OwnedRawFixture {
        ctx,
        raw: Some(arr),
        expected_count: count as i64,
        live_baseline,
    })
}

fn call_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    match jit.call_func_owned(fid, ctx, args) {
        Ok(res) => {
            let v = res
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_int())
                .unwrap_or(-1);
            let _ = ctx.heap.release(res);
            v
        }
        Err(_) => -1,
    }
}

fn call_parse_pins(h: &CompiledHarness, fx: &mut OwnedRawFixture) -> i64 {
    fx.raw.as_ref().map_or(-1, |raw| {
        call_i64(&h.pins_jit, h.fn_parse_pins, &mut fx.ctx, &[raw])
    })
}

fn make_table_fixture(h: &CompiledHarness, count: usize) -> OwnedTableFixture {
    let cap = (count * 2).next_power_of_two() as i64;
    let cnt = count as i64;
    let cap_w = OwnedWord::int(cap);
    let cnt_w = OwnedWord::int(cnt);
    let mut ctx = RtContext::default();
    let keys = h
        .pins_jit
        .call_func_owned(h.fn_build_keys, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let vals = h
        .pins_jit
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

fn call_scalar_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
    call_i64(jit, fid, ctx, &[&OwnedWord::int(n)])
}

fn call_o1_lookup(h: &CompiledHarness, fx: &mut OwnedTableFixture, reps: i64) -> i64 {
    let (Some(keys), Some(vals)) = (fx.keys.as_ref(), fx.vals.as_ref()) else {
        return -1;
    };
    let (m, c, r) = (
        OwnedWord::int(fx.mask),
        OwnedWord::int(fx.count),
        OwnedWord::int(reps),
    );
    call_i64(
        &h.pins_jit,
        h.fn_o1_lookup,
        &mut fx.ctx,
        &[keys, vals, &m, &c, &r],
    )
}

fn call_linear_scan(h: &CompiledHarness, fx: &mut OwnedTableFixture, target: i64) -> i64 {
    fx.keys.as_ref().map_or(-1, |keys| {
        let tw = OwnedWord::int(target);
        call_i64(&h.pins_jit, h.fn_linear_neg, &mut fx.ctx, &[keys, &tw])
    })
}

fn build_pins_manifest(count: usize) -> (String, Vec<String>) {
    let mut text = String::with_capacity(count * 96);
    let mut keys = Vec::with_capacity(count);
    for i in 0..count {
        let mut h = Hasher::new(Domain::Source);
        h.write_u64(i as u64);
        let hex = h.finish().to_hex();
        let key = format!("pkg_{i}@{}", &hex[..8]);
        text.push_str("bytes ");
        text.push_str(&hex);
        text.push(' ');
        text.push_str(&key);
        text.push('\n');
        keys.push(key);
    }
    (text, keys)
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_ecosys_audit_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(!rep.above_preferred);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
    Ok(())
}

fn assert_o1(rep: &ScalingReport) -> BenchRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r9_ecosys_audit_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;

    // 1. Pure-Zed O(N) real `cp_parse_pins` parser + open-addressed dedup (128 -> 1,024, MustAllocate).
    let mut raw_128 = make_raw_pins_fixture(128)?;
    let mut raw_1024 = make_raw_pins_fixture(1024)?;
    let rep_pin_zed = check_scaling(
        "r9_ecosys_zed_parse_pins_128_to_1024",
        128,
        8,
        |n| n == 128,
        |&is_small| {
            let fx = if is_small {
                &mut raw_128
            } else {
                &mut raw_1024
            };
            let v = call_parse_pins(&h, fx);
            assert_eq!(v, fx.expected_count);
            black_box(v);
        },
    )?;
    assert_eq!(raw_128.ctx.heap.live_objects(), raw_128.live_baseline);
    assert_eq!(raw_1024.ctx.heap.live_objects(), raw_1024.live_baseline);
    assert_linear(&rep_pin_zed, BytesExpectation::MustAllocate)?;
    let mut ctx_small = RtContext::default();
    let mut ctx_large = RtContext::default();

    // 2. Live Rust O(N) `PinFile::parse` + `PinFile::index` sweep (256 -> 2,048, MustAllocate).
    let rep_pin_rust = check_scaling(
        "r9_ecosys_rust_pinfile_parse_256_to_2048",
        256,
        8,
        |n| build_pins_manifest(n).0,
        |pins_text| {
            if let Ok(pf) = PinFile::parse(FileId(0), black_box(pins_text)) {
                let idx = pf.index();
                black_box(idx.contains(&PinKind::Bytes, "missing"));
            }
        },
    )?;
    assert_linear(&rep_pin_rust, BytesExpectation::MustAllocate)?;

    // 3. Pure-Zed O(N) cross-pillar conformance sweep (128 -> 1,024, MustAllocate).
    let rep_pillars = check_scaling(
        "r9_ecosys_zed_pillars_sweep_128_to_1024",
        128,
        8,
        |n| n,
        |&n| {
            let ctx = if n == 128 {
                &mut ctx_small
            } else {
                &mut ctx_large
            };
            let v = call_scalar_i64(&h.pillars_jit, h.fn_pillars_sweep, ctx, n as i64);
            assert!(v > 0);
            black_box(v);
        },
    )?;
    assert_eq!(ctx_small.heap.live_objects(), 0);
    assert_eq!(ctx_large.heap.live_objects(), 0);
    assert_linear(&rep_pillars, BytesExpectation::MustAllocate)?;

    // 4. Strict O(1) zero-allocation hash-scoped pin lookup (1,024 -> 8,192, ExpectZero).
    let mut fx_1k = make_table_fixture(&h, 1024);
    let mut fx_8k = make_table_fixture(&h, 8192);
    let rep_o1_zed = check_scaling(
        "r9_ecosys_zed_pin_lookup_o1_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small { &mut fx_1k } else { &mut fx_8k };
            let v = call_o1_lookup(&h, fx, 256);
            assert!(v > 0);
            black_box(v);
        },
    )?;
    assert_eq!(fx_1k.ctx.heap.live_objects(), fx_1k.live_baseline);
    assert_eq!(fx_8k.ctx.heap.live_objects(), fx_8k.live_baseline);
    assert_o1(&rep_o1_zed)?;

    let (pins_1k, keys_1k) = build_pins_manifest(1024);
    let (pins_8k, keys_8k) = build_pins_manifest(8192);
    let pf_1k = PinFile::parse(FileId(0), &pins_1k).map_err(|e| format!("{e:?}"))?;
    let pf_8k = PinFile::parse(FileId(0), &pins_8k).map_err(|e| format!("{e:?}"))?;
    let idx_1k = pf_1k.index();
    let idx_8k = pf_8k.index();
    let probe_1k: Vec<&str> = (0..256)
        .map(|i| keys_1k[(i * 37) % 1024].as_str())
        .collect();
    let probe_8k: Vec<&str> = (0..256)
        .map(|i| keys_8k[(i * 37) % 8192].as_str())
        .collect();
    let rep_o1_rust = check_scaling(
        "r9_ecosys_rust_pin_index_o1_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let (idx, probes) = if is_small {
                (&idx_1k, &probe_1k)
            } else {
                (&idx_8k, &probe_8k)
            };
            let mut hits = 0_usize;
            for &k in probes {
                if idx.get(&PinKind::Bytes, black_box(k)).is_some() {
                    hits += 1;
                }
            }
            assert_eq!(hits, 256);
            black_box(hits);
        },
    )?;
    assert_o1(&rep_o1_rust)?;

    // 5. Three negative controls proving every check can fail deterministically!
    let neg_quad = check_scaling(
        "r9_ecosys_neg_quadratic",
        128,
        8,
        |n| n as u64,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "r9_ecosys_neg_expect_zero_alloc",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_lin = check_scaling(
        "r9_ecosys_neg_linear_under_sublinear",
        1024,
        8,
        |n| n == 1024,
        |&is_small| {
            let fx = if is_small { &mut fx_1k } else { &mut fx_8k };
            black_box(call_linear_scan(&h, fx, -999));
        },
    )?;
    assert!(
        neg_lin
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert_eq!(fx_1k.ctx.heap.live_objects(), fx_1k.live_baseline);
    assert_eq!(fx_8k.ctx.heap.live_objects(), fx_8k.live_baseline);
    eprintln!(
        "[r9_ecosys_audit_scaling] all 3 negative controls PASS (linear_under_sublinear={:.2}x)",
        neg_lin.work_ratio
    );
    Ok(())
}
