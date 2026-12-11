//! Pinned hardware-PMU `1x -> 8x` scaling verification for Ring-2 ecosystem
//! conformance, `zed.pins` diamond resolver, `gj_concat_schema` O(C log C),
//! huge-window `wr_rolling` O(1), and 3 negative controls (`live_objects() == 0`).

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
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file,
};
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
    fns: [FuncId; 8],
}

struct OwnedFixture {
    ctx: RtContext,
    words: Vec<OwnedWord>,
    meta: (i64, i64),
    live_baseline: u64,
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        for w in self.words.drain(..) {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedFixture leaked");
    }
}

fn find_func_id(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let sym = unit.interner.get(name).ok_or(name)?;
    elab.module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn read_stripped(root: &Path, rel: &str) -> Result<String, Box<dyn Error>> {
    let path = root.join(rel);
    let raw = fs::read_to_string(&path)?;
    let s = if raw.starts_with("import ") || raw.contains("\nimport ") {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&path, &pkg)?;
        assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
        link_workspace_to_source(&ws)
    } else {
        raw
    };
    Ok(s.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n"))
}

fn compile_jit(name: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let mut unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{name}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let (m, rc) = (elab.module.clone(), elab.rc_plan.clone());
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut unit.interner),
    };
    Ok((unit, JitModule::compile(&m, &rc, cfg)?))
}

fn compile_harness() -> Result<CompiledHarness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let pins_src = format!(
        "{}\n\n{BENCH_WRAPPERS}\n",
        read_stripped(&root, "zed/apps/conformance/pins_diamond.zed")?
    );
    let (pins_unit, pins_jit) = compile_jit("r9_ecosys_pins_bench.zed", &pins_src)?;
    let df_bench = "\ngj_bench_concat_cols(ln: Vec(int), ld: Vec(int), rn: Vec(int), rd: Vec(int)) -> int = \
        gj_concat_schema(ln, ld, 4, rn, rd, 4, 0, true).out_cols + gj_concat_schema(ln, ld, 4, rn, rd, 4, 1, true).out_cols;\n\
        wr_bench_huge_w(fv: Vec(f64), vv: Vec(int), w: int) -> int = \
        wr_rolling_sum_mean_std(fv, vv, w).len + wr_rolling_minmax_deque(fv, vv, w).len;\nmain() -> int = 0;\n";
    let mut parts = Vec::new();
    for rel in [
        "zed/lib/crypto.zed",
        "zed/lib/net/protobuf.zed",
        "zed/lib/formats/csv_tsv.zed",
        "zed/lib/dataframe/groupby_join.zed",
        "zed/lib/dataframe/window_reshape.zed",
        "zed/apps/conformance/pillars.zed",
    ] {
        parts.push(read_stripped(&root, rel)?);
    }
    let pillars_src = format!("{}\n{df_bench}", parts.join("\n\n"));
    let (pillars_unit, pillars_jit) = compile_jit("r9_ecosys_pillars_bench.zed", &pillars_src)?;
    Ok(CompiledHarness {
        fns: [
            find_func_id(&pins_unit, "cp_bench_parse_pins")?,
            find_func_id(&pillars_unit, "cf_bench_conformance_sweep")?,
            find_func_id(&pins_unit, "cp_pin_table_lookup_o1")?,
            find_func_id(&pins_unit, "cp_pin_linear_scan_neg")?,
            find_func_id(&pins_unit, "cp_build_keys")?,
            find_func_id(&pins_unit, "cp_build_vals")?,
            find_func_id(&pillars_unit, "gj_bench_concat_cols")?,
            find_func_id(&pillars_unit, "wr_bench_huge_w")?,
        ],
        pins_jit,
        pillars_jit,
    })
}

fn alloc_i64_vec(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = xs.iter().map(|&x| OwnedWord::int(x)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

fn make_raw_pins_fixture(count: usize) -> Result<OwnedFixture, Box<dyn Error>> {
    let (pins_text, _) = build_pins_manifest(count);
    let mut ctx = RtContext::default();
    let arr = alloc_i64_vec(
        &mut ctx,
        &pins_text.bytes().map(i64::from).collect::<Vec<_>>(),
    )?;
    let live_baseline = ctx.heap.live_objects();
    assert!(live_baseline > 0, "raw pins fixture init failed");
    Ok(OwnedFixture {
        ctx,
        words: vec![arr],
        meta: (count as i64, 0),
        live_baseline,
    })
}

fn call_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    jit.call_func_owned(fid, ctx, args).map_or(-1, |res| {
        let v = res
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_int())
            .unwrap_or(-1);
        let _ = ctx.heap.release(res);
        v
    })
}

fn make_table_fixture(h: &CompiledHarness, count: usize) -> Result<OwnedFixture, Box<dyn Error>> {
    let (cap, cnt) = ((count * 2).next_power_of_two() as i64, count as i64);
    let (cw, nw, mut ctx) = (
        OwnedWord::int(cap),
        OwnedWord::int(cnt),
        RtContext::default(),
    );
    let keys = h
        .pins_jit
        .call_func_owned(h.fns[4], &mut ctx, &[&cw, &nw])?;
    let vals = h
        .pins_jit
        .call_func_owned(h.fns[5], &mut ctx, &[&cw, &nw])?;
    let live_baseline = ctx.heap.live_objects();
    assert!(live_baseline > 0, "table fixture init failed");
    Ok(OwnedFixture {
        ctx,
        words: vec![keys, vals],
        meta: (cap - 1, cnt),
        live_baseline,
    })
}

fn build_pins_manifest(count: usize) -> (String, Vec<String>) {
    let (mut text, mut keys) = (String::with_capacity(count * 96), Vec::with_capacity(count));
    for i in 0..count {
        let mut h = Hasher::new(Domain::Source);
        h.write_u64(i as u64);
        let hex = h.finish().to_hex();
        let key = format!("pkg_{i}@{}", &hex[..8]);
        text.push_str(&format!("bytes {hex} {key}\n"));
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
    assert!(rep.work_ratio < HARD_LIMIT_RATIO && !rep.above_preferred);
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

    // 1. Pure-Zed O(N) `cp_parse_pins` parser + open-addressed dedup (128 -> 1,024, MustAllocate).
    let (mut raw_128, mut raw_1024) = (make_raw_pins_fixture(128)?, make_raw_pins_fixture(1024)?);
    let rep_pin_zed = check_scaling(
        "r9_ecosys_zed_parse_pins_128_to_1024",
        128,
        8,
        |n| n == 128,
        |&sm| {
            let fx = if sm { &mut raw_128 } else { &mut raw_1024 };
            let v = call_i64(&h.pins_jit, h.fns[0], &mut fx.ctx, &[&fx.words[0]]);
            assert_eq!(v, fx.meta.0);
            black_box(v);
        },
    )?;
    assert_eq!(raw_128.ctx.heap.live_objects(), raw_128.live_baseline);
    assert_eq!(raw_1024.ctx.heap.live_objects(), raw_1024.live_baseline);
    assert_linear(&rep_pin_zed, BytesExpectation::MustAllocate)?;

    // 2. Live Rust O(N) `PinFile::parse` + `PinFile::index` sweep (256 -> 2,048, MustAllocate).
    let rep_pin_rust = check_scaling(
        "r9_ecosys_rust_pinfile_parse_256_to_2048",
        256,
        8,
        |n| build_pins_manifest(n).0,
        |txt| {
            if let Ok(pf) = PinFile::parse(FileId(0), black_box(txt)) {
                black_box(pf.index().contains(&PinKind::Bytes, "missing"));
            }
        },
    )?;
    assert_linear(&rep_pin_rust, BytesExpectation::MustAllocate)?;

    // 3. Pure-Zed O(N) cross-pillar conformance sweep (128 -> 1,024, MustAllocate).
    let (mut ctx_small, mut ctx_large) = (RtContext::default(), RtContext::default());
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
            let v = call_i64(&h.pillars_jit, h.fns[1], ctx, &[&OwnedWord::int(n as i64)]);
            assert!(v > 0);
            black_box(v);
        },
    )?;
    assert_eq!(
        (ctx_small.heap.live_objects(), ctx_large.heap.live_objects()),
        (0, 0)
    );
    assert_linear(&rep_pillars, BytesExpectation::MustAllocate)?;

    // 4. Strict O(1) zero-allocation pin lookup (1,024 -> 8,192, ExpectZero).
    let (mut fx_1k, mut fx_8k) = (make_table_fixture(&h, 1024)?, make_table_fixture(&h, 8192)?);
    let rep_o1_zed = check_scaling(
        "r9_ecosys_zed_pin_lookup_o1_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&sm| {
            let fx = if sm { &mut fx_1k } else { &mut fx_8k };
            let (m, c, r) = (
                OwnedWord::int(fx.meta.0),
                OwnedWord::int(fx.meta.1),
                OwnedWord::int(256),
            );
            let v = call_i64(
                &h.pins_jit,
                h.fns[2],
                &mut fx.ctx,
                &[&fx.words[0], &fx.words[1], &m, &c, &r],
            );
            assert!(v > 0);
            black_box(v);
        },
    )?;
    assert_eq!(fx_1k.ctx.heap.live_objects(), fx_1k.live_baseline);
    assert_eq!(fx_8k.ctx.heap.live_objects(), fx_8k.live_baseline);
    assert_o1(&rep_o1_zed)?;

    let ((pins_1k, keys_1k), (pins_8k, keys_8k)) =
        (build_pins_manifest(1024), build_pins_manifest(8192));
    let pf_1k = PinFile::parse(FileId(0), &pins_1k).map_err(|e| format!("{e:?}"))?;
    let pf_8k = PinFile::parse(FileId(0), &pins_8k).map_err(|e| format!("{e:?}"))?;
    let (idx_1k, idx_8k) = (pf_1k.index(), pf_8k.index());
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
        |&sm| {
            let (idx, probes) = if sm {
                (&idx_1k, &probe_1k)
            } else {
                (&idx_8k, &probe_8k)
            };
            let hits = probes
                .iter()
                .filter(|&&k| idx.get(&PinKind::Bytes, black_box(k)).is_some())
                .count();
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
            black_box((0..n as u64).collect::<Vec<u64>>().len());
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
        |&sm| {
            let fx = if sm { &mut fx_1k } else { &mut fx_8k };
            black_box(call_i64(
                &h.pins_jit,
                h.fns[3],
                &mut fx.ctx,
                &[&fx.words[0], &OwnedWord::int(-999)],
            ));
        },
    )?;
    assert!(
        neg_lin
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert_eq!(
        (fx_1k.ctx.heap.live_objects(), fx_8k.ctx.heap.live_objects()),
        (fx_1k.live_baseline, fx_8k.live_baseline)
    );
    eprintln!(
        "[r9_ecosys_audit_scaling] all 3 negative controls PASS ({:.2}x)",
        neg_lin.work_ratio
    );
    bench_dataframe_hardening_pmu(&h)
}

fn bench_dataframe_hardening_pmu(h: &CompiledHarness) -> BenchRes {
    // 6. O(C log C) `gj_concat_schema` (`256 -> 2,048` cols, formerly O(C^2)!).
    let (mut df_ctx, mut v_w) = (RtContext::default(), Vec::new());
    for n in [256usize, 2_048] {
        let (ln, rn, dt): (Vec<i64>, Vec<i64>, Vec<i64>) = (
            (0..n as i64).collect(),
            (n as i64..(2 * n) as i64).collect(),
            vec![0; n],
        );
        v_w.extend([
            alloc_i64_vec(&mut df_ctx, &ln)?,
            alloc_i64_vec(&mut df_ctx, &dt)?,
            alloc_i64_vec(&mut df_ctx, &rn)?,
            alloc_i64_vec(&mut df_ctx, &dt)?,
        ]);
    }
    let base_live = df_ctx.heap.live_objects();
    let (f_con, f_hw) = (h.fns[6], h.fns[7]);
    let rep_cc = check_scaling(
        "r9_df_concat_schema_256_to_2048",
        256,
        3,
        |n| n == 256,
        |&sm| {
            let a = if sm { &v_w[0..4] } else { &v_w[4..8] };
            let v = call_i64(
                &h.pillars_jit,
                f_con,
                &mut df_ctx,
                &[&a[0], &a[1], &a[2], &a[3]],
            );
            assert_eq!(v, if sm { 1_024 } else { 8_192 });
            black_box(v);
        },
    )?;
    assert_eq!(df_ctx.heap.live_objects(), base_live);
    for w in v_w {
        df_ctx.heap.release(w)?;
    }
    log_report(&rep_cc);
    rep_cc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_cc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_cc.work_ratio < HARD_LIMIT_RATIO);
    assert!(rep_cc.bytes_ratio.is_none_or(|b| b < HARD_LIMIT_RATIO));

    // 7. O(1) huge-window guard (`wr_rolling_*` with `w = 1M -> 8M` on 4 rows, formerly O(w) DoS!).
    let fws = [1.0, 2.0, 3.0, 4.0].map(OwnedWord::f64);
    let fv = df_ctx.heap.alloc_array_owned(&fws.each_ref())?;
    let vv = alloc_i64_vec(&mut df_ctx, &[1, 1, 1, 1])?;
    let hw_live = df_ctx.heap.live_objects();
    let rep_hw = check_scaling(
        "r9_df_rolling_huge_w_o1_1m_to_8m",
        1_000_000,
        3,
        |w| OwnedWord::int(w as i64),
        |wa| {
            let v = call_i64(&h.pillars_jit, f_hw, &mut df_ctx, &[&fv, &vv, wa]);
            assert_eq!(v, 8);
            black_box(v);
        },
    )?;
    assert_eq!(df_ctx.heap.live_objects(), hw_live);
    for w in [fv, vv] {
        df_ctx.heap.release(w)?;
    }
    assert_eq!(df_ctx.heap.live_objects(), 0);
    log_report(&rep_hw);
    rep_hw.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}
