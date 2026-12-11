#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for synced pure-Zed `zed/selfhost/diag/`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Compiles `zed/selfhost/diag/` once outside measurement and pre-builds every
//! `RuleIndex`, 383-rule `RuleCatalog`, query table, `SourceMap`, and `DiagBag`
//! strictly in `setup(n)` (with `Drop` running after measurement stops in
//! `check_scaling_fresh`), verifying:
//! 1. `O(1)` `ExpectZero` (`0 -> 0 B`, `<= 1.5x`) `RuleIndex` lookup as indexed
//!    rule count scales `64 -> 512`;
//! 2. `O(1)` `ExpectZero` (`0 -> 0 B`, `<= 1.5x`) 383-rule `RuleCatalog` lookup
//!    over live `n`-dependent queries (`64 -> 512`);
//! 3. Linear `O(n)`/`O(n log n)` (`<= 9.0x` preferred / `< 10.5x` hard cap,
//!    `MustAllocate`) `DiagBag` sort/dedup + plain & JSON batch rendering;
//! 4. All 3 fail-closed negative controls (`WorkLimitExceeded`,
//!    `UnexpectedAllocation`, `SublinearLimitExceeded`).

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_diag::all_rules;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_delta_diag_sc_{label}_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> BenchRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            walk_zed(&path, out)?;
        } else {
            out.push(path);
        }
    }
    out.sort();
    Ok(())
}

struct CompiledBench {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledBench {
    fn compile(label: &str, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let tmp = TempDirGuard::new(label)?;
        let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
            options = \"bootstrap, deterministic\";\n";
        fs::write(tmp.0.join("zed.manifest"), manifest)?;
        let selfhost_root = Path::new(ROOT).join("zed/selfhost");
        let mut files = Vec::new();
        walk_zed(&selfhost_root.join("diag"), &mut files)?;
        walk_zed(&selfhost_root.join("span"), &mut files)?;
        for f in files {
            let rel = f.strip_prefix(&selfhost_root)?;
            let dst = tmp.0.join(rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::copy(&f, dst)?;
        }
        let entry = tmp.0.join("bench_entry.zed");
        fs::write(&entry, entry_src)?;
        let pkg = PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&entry, &pkg)?;
        assert!(
            !ws.has_errors(),
            "bench workspace load error:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let linked = link_workspace_to_source(&ws);
        let cfg = CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        };
        let unit = compile_source_with_mode("bench_entry.zed", &linked, cfg, DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn func_id(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let res = self.unit.residual().ok_or("missing residual ZIR")?;
        for (fid, f) in res.residual_module.funcs.iter_enumerated() {
            if f.name == sym {
                return Ok(fid);
            }
        }
        Err(format!("residual func `{name}` not found").into())
    }
}

const BENCH_ZED_SRC: &str = r#"
//! Scaling benchmark entrypoints for `zed/selfhost/diag/`.

import diag.bag.{DiagBag, diag_bag_into_sorted, diag_bag_new, diag_bag_push};

import diag.diag_catalog.{RuleCatalog, rule_catalog_lookup_idx, rule_catalog_new};

import diag.diag_catalog_index.{RuleIndex, rule_index_from_codes, rule_index_get};

import diag.model.{diag_error, diag_with_note, diag_with_secondary_label};

import diag.render_json.{render_json_batch};

import diag.render_text.{render_plain_batch};

import diag.text_util.{diag_int_dec};

import span.source.{SourceMap, source_map_new};

import span.types.{BytePos, Span, file_id_synthetic};

bench_build_rule_index(n: int) -> RuleIndex {
  codes = loop i {
    initial .out: [Utf8String] = [];
    while i < n;
    out' = out.push("E_BENCH_RULE_" ++ diag_int_dec(i));
  }.out;
  rule_index_from_codes(codes)
}

bench_probe_rule_index(idx: RuleIndex, query: Utf8String) -> int =
  match rule_index_get(idx, query) { #notFound -> -1, v -> v };

bench_build_catalog() -> RuleCatalog = rule_catalog_new();

bench_probe_catalog(cat: RuleCatalog, query: Utf8String) -> int =
  match rule_catalog_lookup_idx(cat, query) { #notFound -> -1, v -> v };

struct BagBenchFx { bag: DiagBag, sm: SourceMap }

bench_build_bag_fx(n: int) -> BagBenchFx {
  src = loop i {
    initial .out = "";
    while i < n;
    out' = out ++ "x" ++ diag_int_dec(i) ++ " = 1 / 0;\n";
  }.out;
  (sm, f0) = match source_map_new().add_file_raw("scale.zed", src) {
    #fileTooLarge(_, _) -> (source_map_new(), file_id_synthetic()),
    #tooManyFiles -> (source_map_new(), file_id_synthetic()),
    pair -> pair,
  };
  bag = loop i {
    initial .cur = diag_bag_new();
    while i < n;
    // Reverse insertion order plus periodic duplicates exercises both merge sort and dedup.
    rev = n - 1 - i;
    off = min(rev * 8, max(src.byte_len - 4, 0));
    sp = Span(file: f0, start: BytePos(raw: off), end: BytePos(raw: off + 3));
    doc = diag_with_note(
      diag_with_secondary_label(
        diag_error("E_SCALE_DIV0", sp, "division by zero #" ++ diag_int_dec(rev)),
        sp,
        "divisor is zero",
      ),
      "guard divisor before dividing",
    );
    next = diag_bag_push(cur, doc);
    cur' = if i mod 8 == 0 then diag_bag_push(next, doc) else next;
  }.cur;
  BagBenchFx(bag:, sm:)
}

bench_bag_sort_dedup_render(fx: BagBenchFx) -> int {
  sorted = diag_bag_into_sorted(fx.bag);
  plain = render_plain_batch(sorted, fx.sm);
  json = render_json_batch(sorted, fx.sm);
  sorted.len + plain.byte_len + json.byte_len
}

main() -> int = 0;
"#;

struct LookupFx {
    rt: RtContext,
    handle: OwnedWord,
    queries: Vec<OwnedWord>,
}

impl Drop for LookupFx {
    fn drop(&mut self) {
        for q in self.queries.drain(..) {
            let _ = self.rt.heap.release(q);
        }
        let h = std::mem::replace(&mut self.handle, OwnedWord::unit());
        let _ = self.rt.heap.release(h);
    }
}

struct BagFx {
    rt: RtContext,
    fx_word: OwnedWord,
}

impl Drop for BagFx {
    fn drop(&mut self) {
        let w = std::mem::replace(&mut self.fx_word, OwnedWord::unit());
        let _ = self.rt.heap.release(w);
    }
}

fn build_lookup_queries(rt: &mut RtContext, strs: impl Iterator<Item = String>) -> Vec<OwnedWord> {
    let mut queries = Vec::with_capacity(64);
    for s in strs {
        if let Ok(w) = rt.heap.alloc_rope_str_owned(&s) {
            queries.push(w);
        }
    }
    assert_eq!(queries.len(), 64);
    queries
}

fn call_jit_or_unit(
    jit: &JitModule,
    func: FuncId,
    rt: &mut RtContext,
    args: &[&OwnedWord],
) -> OwnedWord {
    let res = jit.call_func_owned(func, rt, args);
    assert!(res.is_ok(), "JIT call failed: {res:?}");
    res.unwrap_or_else(|_| OwnedWord::unit())
}

fn run_lookup_queries(jit: &JitModule, func: FuncId, mut fx: LookupFx) -> (LookupFx, i64) {
    let mut acc = 0i64;
    for q in &fx.queries {
        let res = call_jit_or_unit(jit, func, &mut fx.rt, &[&fx.handle, q]);
        acc = acc.wrapping_add(res.as_int().unwrap_or(0));
    }
    (fx, black_box(acc))
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r8_delta_sync_diag_scaling] {} ({:?}): work={:.3}x ({}->{}) bytes={}->{} B",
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

fn assert_linear_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r8_delta_sync_diag_scaling] {} ({:?}): work={:.3}x ({}->{}) bytes={:?} ({}->{})",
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
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO && br < HARD_LIMIT_RATIO);
    if !cfg!(debug_assertions) {
        assert!(rep.work_ratio <= PREFERRED_RATIO && br <= PREFERRED_RATIO);
    }
    Ok(())
}

#[test]
fn diag_delta_sync_scaling_suite() -> BenchRes {
    let bench = CompiledBench::compile("diag_scale", BENCH_ZED_SRC)?;
    let fn_build_idx = bench.func_id("bench_build_rule_index")?;
    let fn_probe_idx = bench.func_id("bench_probe_rule_index")?;
    let fn_build_cat = bench.func_id("bench_build_catalog")?;
    let fn_probe_cat = bench.func_id("bench_probe_catalog")?;
    let fn_build_bag = bench.func_id("bench_build_bag_fx")?;
    let fn_sort_render = bench.func_id("bench_bag_sort_dedup_render")?;

    // 1. O(1) ExpectZero (`0 -> 0 B`, `<= 1.5x`) RuleIndex lookup as table size scales 64 -> 512.
    let idx_rep = check_scaling_fresh(
        "diag_rule_index_o1_lookup_64_to_512",
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let handle = call_jit_or_unit(&bench.jit, fn_build_idx, &mut rt, &[&n_arg]);
            let queries = build_lookup_queries(
                &mut rt,
                (0..64usize).map(|k| match k % 4 {
                    0 => format!("E_BENCH_RULE_{}", (k * 37 + n / 2) % n),
                    1 => format!("e_bench_rule_{}", (k * 19 + n - 1) % n),
                    2 => format!("  e_Bench_Rule_{}  ", (k * 53 + n / 3) % n),
                    _ => "E_NONEXISTENT_SENTINEL".to_owned(),
                }),
            );
            LookupFx {
                rt,
                handle,
                queries,
            }
        },
        |fx| run_lookup_queries(&bench.jit, fn_probe_idx, fx),
    )?;
    assert_o1_zero_alloc(&idx_rep)?;

    // 2. O(1) ExpectZero (`0 -> 0 B`, `<= 1.5x`) real 383-rule catalog lookup over live n-dependent queries.
    let rust_codes: Vec<&'static str> = all_rules().iter().map(|r| r.code).collect();
    let cat_rep = check_scaling_fresh(
        "diag_catalog_383_o1_lookup_64_to_512",
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let handle = call_jit_or_unit(&bench.jit, fn_build_cat, &mut rt, &[]);
            let queries = build_lookup_queries(
                &mut rt,
                (0..64usize).map(|k| {
                    let code = rust_codes[(n + k * 11) % rust_codes.len()];
                    match k % 4 {
                        0 => code.to_owned(),
                        1 => code.to_ascii_lowercase(),
                        2 => format!("  {}  ", code.to_ascii_lowercase()),
                        _ => "E_NONEXISTENT_SENTINEL".to_owned(),
                    }
                }),
            );
            LookupFx {
                rt,
                handle,
                queries,
            }
        },
        |fx| run_lookup_queries(&bench.jit, fn_probe_cat, fx),
    )?;
    assert_o1_zero_alloc(&cat_rep)?;

    // 3. Linear O(n)/O(n log n) (`<= 9.0x` preferred, `MustAllocate`) DiagBag sort/dedup + plain & JSON render.
    let bag_rep = check_scaling_fresh(
        "diag_bag_sort_dedup_render_64_to_512",
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let n_arg = OwnedWord::int(n as i64);
            let fx_word = call_jit_or_unit(&bench.jit, fn_build_bag, &mut rt, &[&n_arg]);
            BagFx { rt, fx_word }
        },
        |mut fx| {
            let res = call_jit_or_unit(&bench.jit, fn_sort_render, &mut fx.rt, &[&fx.fx_word]);
            let total = res.as_int().unwrap_or(0);
            assert!(total > 0);
            (fx, black_box(total))
        },
    )?;
    assert_linear_alloc(&bag_rep)?;

    // Explicit RtHeap leak verification after releasing all three benchmark fixtures.
    let mut rt = RtContext::default();
    let n_arg = OwnedWord::int(32);
    let h = bench
        .jit
        .call_func_owned(fn_build_bag, &mut rt, &[&n_arg])?;
    let r = bench.jit.call_func_owned(fn_sort_render, &mut rt, &[&h])?;
    assert!(r.as_int().unwrap_or(0) > 0);
    rt.heap.release(r).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(h).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "RtHeap leaked objects");

    // 4. All 3 fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).
    let neg_quad = check_scaling(
        "neg_ctrl_work_limit_exceeded_diag",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc_diag",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation under ExpectZero"
    );

    let neg_sublin = check_scaling(
        "neg_ctrl_sublinear_limit_exceeded_diag",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            neg_sublin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded on O(n) loop"
    );
    Ok(())
}
