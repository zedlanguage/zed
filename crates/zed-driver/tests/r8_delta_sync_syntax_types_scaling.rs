#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for synced pure-Zed `zed/selfhost/{syntax,types}/`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles both cones and builds all inputs, `TypeArena`, `CanonicalIntervalSet`, and
//! `FacetRegistry` strictly in `setup(n)` (with `Drop` after measurement in `check_scaling_fresh`):
//! 1. `zed/selfhost/syntax/` parse + `CanonFmt(DotAssign)` with `?` holes & `as`/`into` remap;
//! 2. `zed/selfhost/types/` subtype + `CanonicalIntervalSet` + facet check;
//! 3. `O(1)` `ExpectZero` (`0 -> 0 B`, `<= 1.5x`) `LANG_FACTS`/`PRELUDE_ROWS` + dynamic `FacetRegistry`;
//! 4. All 3 fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    DiagFormat, PackageConfig, discover_zed_files, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_types::{language_defined_facts, prelude_facet_defs};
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
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_delta_synty_sc_{label}_{}_{id}",
            std::process::id()
        ));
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

fn stage_pkgs(label: &str, pkgs: &[&str]) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let sh = Path::new(ROOT).join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), tmp.0.join("zed.manifest"))?;
    for p in pkgs {
        for f in discover_zed_files(&sh.join(p))? {
            let dst = tmp.0.join(f.strip_prefix(&sh)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&f, dst)?;
        }
    }
    Ok(tmp)
}

struct CompiledBench {
    func_ids: std::collections::BTreeMap<String, FuncId>,
    jit: JitModule,
}
impl CompiledBench {
    fn compile(
        label: &str,
        pkgs: &[&str],
        entry_src: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
        let tmp = stage_pkgs(label, pkgs)?;
        let entry = tmp.0.join("bench_entry.zed");
        fs::write(&entry, entry_src)?;
        let cfg = PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&entry, &cfg)?;
        let d = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        assert!(!ws.has_errors(), "bench workspace error:\n{d}");
        let linked = link_workspace_to_source(&ws);
        let mut it = Interner::new();
        let (p, r, t) = zed_check::check_module_source_with_config(
            FileId(0),
            &linked,
            &mut it,
            zed_check::CheckConfig::DOT_ASSIGN,
        );
        assert!(p.errors.is_empty() && r.errors.is_empty() && t.diags.error_count() == 0);
        let mut roots = Vec::with_capacity(entries.len());
        let mut syms = Vec::with_capacity(entries.len());
        for &w in entries {
            let suf = format!("_pub_{w}");
            let (id, s) = r
                .defs
                .iter_enumerated()
                .find(|(_, d)| {
                    let raw = it.resolve_or_empty(d.name);
                    d.is_top && (raw == w || (raw.starts_with("__zed_u") && raw.ends_with(&suf)))
                })
                .map(|(id, d)| (id, d.name))
                .ok_or_else(|| format!("missing `{w}`"))?;
            roots.push(id);
            syms.push((w.to_owned(), s));
        }
        let elab = elaborate_unit_checked_with_roots(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &[],
            &ElabReachRoots::Explicit(roots),
            &it,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &it)?;
        let mut func_ids = std::collections::BTreeMap::new();
        for (name, sym) in syms {
            for (fid, f) in res.residual_module.funcs.iter_enumerated() {
                if f.name == sym {
                    func_ids.insert(name.clone(), fid);
                }
            }
        }
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: AtomTable::from_interner(&mut it),
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self { func_ids, jit })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.func_ids
            .get(name)
            .copied()
            .ok_or_else(|| format!("func `{name}` not found").into())
    }
}

const SYNTAX_BENCH_SRC: &str = r##"//! Syntax scaling entry.
import intern.interner.{interner_new};
import span.types.{file_id_new};
import syntax.ast.{arena_expr_count};
import syntax.format.canon.{format_source_canonical_with_mode};
import syntax.parser.{parse_module_with_mode};
bench_parse_and_format(src: Utf8String) -> int {
  (_it, parsed) = parse_module_with_mode(file_id_new(0), src, interner_new(), #dotAssign);
  fl = match format_source_canonical_with_mode(file_id_new(0), src, #dotAssign) { #astMismatch(_) -> 0, #commentRelocated(_) -> 0, #parseFailed(_) -> 0, #reparseFailed(_) -> 0, out -> out.formatted.byte_len };
  arena_expr_count(parsed.arena) + fl + parsed.errors.len
}
main() -> int = 0;"##;

const TYPES_BENCH_SRC: &str = r##"//! Types scaling entry.
import domains.interval.{iv_from_i64}; import types.arena.{ty_arena_new};
import types.arena_ctors.{arena_int_interval, arena_tuple}; import types.arena_node.{TypeArena, TypeId, arena_unfolded_mu};
import types.core_rt.fmt_num.{int_to_str}; import types.mu.{arena_mu, mu_var};
import types.facet.{FacetRegistry, facet_def_new, facet_registry_get_by_name, facet_registry_lookup_lang_fact, facet_registry_register_facet, facet_registry_with_prelude};
import types.facet.defs.{FacetDefInput}; import types.facet.lattice.{lattice_trivial}; import types.facet.target.{facet_target_value};
import types.interval_set.{CanonicalIntervalSet, ClosedInterval, cis_contains, cis_diff, cis_from_intervals, cis_intersect, cis_total_len, cis_union};
import types.subtype.{is_subtype}; import types.union_tracker_cover.{cover_index_new, cover_index_record, cover_span_find_point};
struct TypesScaleFx { arena: TypeArena, sub_ids: [int], sup_ids: [int], s1: CanonicalIntervalSet, s2: CanonicalIntervalSet, reg: FacetRegistry }
struct MuCoverFx { dag_ar: TypeArena, dag_body: int, cov_ar: TypeArena, desc_ids: [int] }
bench_build_types_fx(n: int) -> TypesScaleFx {
  b = loop i {
    initial .ar = ty_arena_new(); initial .subs: [int] = []; initial .sups: [int] = []; initial .ivs1: [ClosedInterval] = []; initial .ivs2: [ClosedInterval] = [];
    while i < n;
    lo = i * 4; r1 = arena_int_interval(ar, iv_from_i64(lo, lo + 1)); r2 = arena_int_interval(r1.arena, iv_from_i64(lo, lo + 3));
    ar' = r2.arena; subs' = subs.push(r1.id.raw); sups' = sups.push(r2.id.raw);
    ivs1' = ivs1.push(ClosedInterval(lo:, hi: lo + 1)); ivs2' = ivs2.push(ClosedInterval(lo: lo + 1, hi: lo + 2));
  };
  TypesScaleFx(arena: b.ar, sub_ids: b.subs, sup_ids: b.sups, s1: cis_from_intervals(b.ivs1), s2: cis_from_intervals(b.ivs2), reg: facet_registry_with_prelude())
}
bench_run_types_fx(fx: TypesScaleFx) -> int {
  sh = loop i { initial .acc = 0; while i < fx.sub_ids.len; a = fx.sub_ids[i] else #outOfBounds -> 0; b = fx.sup_ids[i] else #outOfBounds -> 0; acc' = acc + (match is_subtype(fx.arena, a, b) { #ok(ok) -> if ok then 1 else 0, #refusal(_) -> 0 }); }.acc;
  u = cis_union(fx.s1, fx.s2); inter = cis_intersect(fx.s1, fx.s2); diff = cis_diff(fx.s1, fx.s2);
  qh = loop i { initial .acc = 0; while i < fx.sub_ids.len; acc' = acc + (if cis_contains(u, i * 4 + 1) then 1 else 0); }.acc;
  iw = match facet_registry_lookup_lang_fact(fx.reg, "idempotentWrite") { #none -> 0, _ -> 1 };
  sh + qh + cis_total_len(inter) + cis_total_len(diff) + iw
}
bench_build_mu_cover_fx(n: int) -> MuCoverFx {
  v0 = mu_var(ty_arena_new(), 0);
  dag = loop i { initial .ar = v0.arena; initial .cur = v0.id; while i < n; tp = arena_tuple(ar, [TypeId(raw: cur), TypeId(raw: cur)]); ar' = tp.arena; cur' = tp.id.raw; };
  cov = loop i { initial .ar = ty_arena_new(); initial .ids: [int] = []; while i < n; k = n - 1 - i; r = arena_int_interval(ar, iv_from_i64(k * 4, k * 4 + 1)); ar' = r.arena; ids' = ids.push(r.id.raw); };
  MuCoverFx(dag_ar: dag.ar, dag_body: dag.cur, cov_ar: cov.ar, desc_ids: cov.ids)
}
bench_run_mu_cover_fx(fx: MuCoverFx) -> int {
  mu_ok = match arena_mu(fx.dag_ar, false, 0, fx.dag_body) { #err(_) -> 0, #ok(o) -> match arena_unfolded_mu(o.arena, TypeId(raw: o.id)) { #none -> 0, _ -> 1 } };
  n = fx.desc_ids.len;
  ci = loop i { initial .c = cover_index_new(false, 0); while i < n; c' = cover_index_record(c, fx.cov_ar, n - 1 - i, fx.desc_ids[i] else #outOfBounds -> 0); }.c;
  hits = loop i { initial .h = 0; while i < n; h' = h + (match cover_span_find_point(ci.int_spans, #finite(i * 4)) { #none -> 0, _ -> 1 }); }.h;
  mu_ok + hits
}
bench_build_registry_n(n: int) -> FacetRegistry = loop i {
  initial .reg = facet_registry_with_prelude(); while i < n;
  inp = FacetDefInput(name: "benchFacet_" ++ int_to_str(i), kind: #hint, transfer_class: #evidenceHint, lattice: lattice_trivial("top"), has_holds: false, printed_form: #with, targets: facet_target_value(), type_change: #identity, removable: false, repeatable: false);
  reg' = match facet_def_new(inp) { #err(_) -> reg, #ok(d) -> match facet_registry_register_facet(reg, d) { #err(_) -> reg, #ok(o) -> o.registry } };
}.reg;
bench_probe_lang_and_facet(reg: FacetRegistry, ql: Utf8String, qf: Utf8String) -> int =
  (match facet_registry_lookup_lang_fact(reg, ql) { #none -> 0, lf -> lf.targets.bits })
  + (match facet_registry_get_by_name(reg, qf) { #none -> 0, fd -> fd.targets.bits });
main() -> int = 0;"##;

struct OneWordFx {
    rt: RtContext,
    word: OwnedWord,
}
impl Drop for OneWordFx {
    fn drop(&mut self) {
        let w = std::mem::replace(&mut self.word, OwnedWord::unit());
        let _ = self.rt.heap.release(w);
    }
}

struct LookupFx {
    rt: RtContext,
    reg: OwnedWord,
    lang_queries: Vec<OwnedWord>,
    facet_queries: Vec<OwnedWord>,
}
impl Drop for LookupFx {
    fn drop(&mut self) {
        for q in self
            .lang_queries
            .drain(..)
            .chain(self.facet_queries.drain(..))
        {
            let _ = self.rt.heap.release(q);
        }
        let r = std::mem::replace(&mut self.reg, OwnedWord::unit());
        let _ = self.rt.heap.release(r);
    }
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

fn build_dot_hole_source(n: usize) -> String {
    let mut s = String::with_capacity(n * 130);
    for i in 0..n {
        s.push_str(&format!(
            "// Note ({i}) [ref {i}]\n\nf_{i}(x: ?) -> ? {{\n  .a = x + {i};\n  .b = ?;\n  _ = m as k -> v into k -> v;\n}}\n\n"
        ));
    }
    s
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[scaling] {} ({:?}): work={:.3}x ({}->{}) bytes={}->{} B",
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
        "[scaling] {} ({:?}): work={:.3}x ({}->{}) bytes={:?} ({}->{})",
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

fn run_pair_scaling(name: &str, jit: &JitModule, f_build: FuncId, f_run: FuncId) -> BenchRes {
    let rep = check_scaling_fresh(
        name,
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let word = call_jit_or_unit(jit, f_build, &mut rt, &[&OwnedWord::int(n as i64)]);
            OneWordFx { rt, word }
        },
        |mut fx| {
            let v = call_jit_or_unit(jit, f_run, &mut fx.rt, &[&fx.word])
                .as_int()
                .unwrap_or(0);
            assert!(v > 0);
            (fx, black_box(v))
        },
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn syntax_types_delta_sync_scaling_suite() -> BenchRes {
    let syn_bench = CompiledBench::compile(
        "syn_scale",
        &["span", "intern", "hash", "ds", "syntax"],
        SYNTAX_BENCH_SRC,
        &["bench_parse_and_format"],
    )?;
    let fn_syn = syn_bench.fid("bench_parse_and_format")?;
    let syn_rep = check_scaling_fresh(
        "syntax_holes_dot_assign_parse_fmt_64_to_512",
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let word = rt
                .heap
                .alloc_rope_str_owned(&build_dot_hole_source(n))
                .unwrap_or_else(|_| OwnedWord::unit());
            OneWordFx { rt, word }
        },
        |mut fx| {
            let v = call_jit_or_unit(&syn_bench.jit, fn_syn, &mut fx.rt, &[&fx.word])
                .as_int()
                .unwrap_or(0);
            assert!(v > 0);
            (fx, black_box(v))
        },
    )?;
    assert_linear_alloc(&syn_rep)?;

    let ty_bench = CompiledBench::compile(
        "ty_scale",
        &["span", "intern", "hash", "ds", "num", "domains", "types"],
        TYPES_BENCH_SRC,
        &[
            "bench_build_types_fx",
            "bench_run_types_fx",
            "bench_build_mu_cover_fx",
            "bench_run_mu_cover_fx",
            "bench_build_registry_n",
            "bench_probe_lang_and_facet",
        ],
    )?;
    let (fn_build_ty, fn_run_ty) = (
        ty_bench.fid("bench_build_types_fx")?,
        ty_bench.fid("bench_run_types_fx")?,
    );
    let (fn_build_mc, fn_run_mc) = (
        ty_bench.fid("bench_build_mu_cover_fx")?,
        ty_bench.fid("bench_run_mu_cover_fx")?,
    );
    let (fn_build_reg, fn_probe_reg) = (
        ty_bench.fid("bench_build_registry_n")?,
        ty_bench.fid("bench_probe_lang_and_facet")?,
    );
    run_pair_scaling(
        "types_subtype_interval_facet_64_to_512",
        &ty_bench.jit,
        fn_build_ty,
        fn_run_ty,
    )?;
    run_pair_scaling(
        "types_mu_dag_unfold_and_cover_avl_64_to_512",
        &ty_bench.jit,
        fn_build_mc,
        fn_run_mc,
    )?;

    let lang_names: Vec<&'static str> = language_defined_facts().iter().map(|f| f.name).collect();
    let prelude_names: Vec<String> = prelude_facet_defs().into_iter().map(|f| f.name).collect();
    let o1_rep = check_scaling_fresh(
        "types_facet_lang_prelude_o1_lookup_64_to_512",
        64,
        5,
        |n| {
            let mut rt = RtContext::default();
            let reg = call_jit_or_unit(
                &ty_bench.jit,
                fn_build_reg,
                &mut rt,
                &[&OwnedWord::int(n as i64)],
            );
            let (mut lang_queries, mut facet_queries) =
                (Vec::with_capacity(64), Vec::with_capacity(64));
            for k in 0..64usize {
                let lq = if k % 8 == 7 {
                    "nonexistentLangFact"
                } else {
                    lang_names[(n + k * 7) % lang_names.len()]
                };
                let fq = match k % 4 {
                    0 => prelude_names[(n + k * 5) % prelude_names.len()].clone(),
                    1 => format!("benchFacet_{}", (k * 37 + n / 2) % n),
                    2 => "idempotentWrite".to_owned(),
                    _ => "nonexistentFacet".to_owned(),
                };
                if let Ok(w) = rt.heap.alloc_rope_str_owned(lq) {
                    lang_queries.push(w);
                }
                if let Ok(w) = rt.heap.alloc_rope_str_owned(&fq) {
                    facet_queries.push(w);
                }
            }
            assert_eq!((lang_queries.len(), facet_queries.len()), (64, 64));
            LookupFx {
                rt,
                reg,
                lang_queries,
                facet_queries,
            }
        },
        |mut fx| {
            let mut acc = 0i64;
            for (lq, fq) in fx.lang_queries.iter().zip(&fx.facet_queries) {
                acc = acc.wrapping_add(
                    call_jit_or_unit(&ty_bench.jit, fn_probe_reg, &mut fx.rt, &[&fx.reg, lq, fq])
                        .as_int()
                        .unwrap_or(0),
                );
            }
            (fx, black_box(acc))
        },
    )?;
    assert_o1_zero_alloc(&o1_rep)?;

    let mut rt = RtContext::default();
    let h = ty_bench
        .jit
        .call_func_owned(fn_build_ty, &mut rt, &[&OwnedWord::int(16)])?;
    let r = ty_bench.jit.call_func_owned(fn_run_ty, &mut rt, &[&h])?;
    assert!(r.as_int().unwrap_or(0) > 0);
    rt.heap.release(r).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(h).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "RtHeap leaked objects");

    // Negative controls: WorkLimitExceeded, UnexpectedAllocation, SublinearLimitExceeded.
    let neg_q = check_scaling(
        "neg_ctrl_work_limit_synty",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(((i ^ j) & 15) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg_q, Err(BenchError::WorkLimitExceeded { .. })));
    let neg_a = check_scaling(
        "neg_ctrl_alloc_synty",
        64,
        5,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_a.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_s = check_scaling(
        "neg_ctrl_sublin_synty",
        64,
        5,
        |n| n,
        |&n| black_box((0..n).fold(0u64, |a, i| a.wrapping_add(black_box(i as u64)))),
    )?;
    assert!(matches!(
        neg_s.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
