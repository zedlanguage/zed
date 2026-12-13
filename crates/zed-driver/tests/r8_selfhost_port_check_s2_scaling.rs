//! Pinned hardware-PMU `1x -> 8x` scaling suite for the Shard 2 `zed/selfhost/check/` port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `check_unit_obligations` + erased-`callLocation`
//!    digest over pre-parsed `N -> 8N` declarations.
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `eval_dag` (`error_bounds`) over pre-built
//!    `N -> 8N`-node numeric DAGs.
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `check_unit_erased` over pre-parsed `N -> 8N` structs.
//! 4. `O(1)` (`<= 1.5x`, `BytesExpectation::ExpectZero`) fast-path `erased_report_is_field_erased`
//!    lookup over pre-built reports of size `N -> 8N`.
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation` both fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const STAGE_PKGS: [&str; 13] = [
    "check", "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "span",
    "syntax", "types", "zir",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SCALING_GLUE: &str = r#"//! Pre-parsed `1x -> 8x` scaling probes for check modules.
import check.erased.check.{check_unit_erased};
import check.error_bounds.eval_run.{eval_dag};
import check.error_bounds.interval.{BoundInterval, LoweredInputInfo, LoweredNode, LoweredNumericDag};
import check.obligations.call_loc_hash.{semantic_ast_digest_erasing_call_location};
import check.obligations.check.{check_unit_obligations};
import check.obligations.model.{policy_default};
import intern.interner.{StringInterner, interner_new};
import num.rat.{rat_one, rat_zero};
import span.types.{FileId, span_synthetic};
import syntax.parser.{ParseOutput, parse_module_with_mode};
struct ParsedUnit { it: StringInterner, po: ParseOutput, src: Utf8String }
bench_parse(src: Utf8String) -> ParsedUnit {
  (it, po) = parse_module_with_mode(FileId(raw: 0), src, interner_new(), #dotAssign);
  ParsedUnit(it:, po:, src:)
}
probe_obligations_linear(u: ParsedUnit) -> int {
  rep = check_unit_obligations(u.po.arena, u.po.top_decls, u.it, u.src, policy_default());
  _d = semantic_ast_digest_erasing_call_location(u.po.arena, u.po.top_decls, u.it);
  _ = _d;
  rep.obligations.len + 1
}
probe_erased_linear(u: ParsedUnit) -> int = check_unit_erased(u.po.arena, u.po.top_decls, u.it).layouts.len + 1;
bench_build_dag(n: int) -> LoweredNumericDag {
  dom = BoundInterval(lo: rat_zero(), hi: rat_one());
  n0 = LoweredNode(op: #input(LoweredInputInfo(index: 0, name: "x", domain: dom)), carrier: #f64);
  n1 = LoweredNode(op: #input(LoweredInputInfo(index: 1, name: "y", domain: dom)), carrier: #f64);
  nodes = loop i {
    initial .ns: [LoweredNode] = [n0, n1];
    while i < n;
    ns' = ns.push(LoweredNode(op: #add(ns.len - 1, 0), carrier: #f64));
  }.ns;
  LoweredNumericDag(name: "chain", span: span_synthetic(), nodes:)
}
probe_eval_dag_linear(dag: LoweredNumericDag) -> int = match eval_dag(dag) { #ok(s) -> s.vals.len, #err(_) -> -1 };
main() -> int = 1;
"#;

const O1_QUERY_GLUE: &str = r#"//! Closure-free zero-allocation `O(1)` lookup harness for `erased_report_is_field_erased`.
import check.erased.check.{ErasedUnitReport, erased_report_is_field_erased};
import check.erased.index.{erased_field_key};
import intern.interner.{SymId};
struct ErasedLookupCtx { rep: ErasedUnitReport, s_sym: SymId, f_sym: SymId }
bench_build_o1_ctx(n: int) -> ErasedLookupCtx {
  f_sym = SymId(raw: 7);
  fl = loop i {
    initial .m: Map(int, bool) = Map();
    while i < n;
    m' = m.set(erased_field_key(SymId(raw: 100 + i), f_sym), true);
  }.m;
  rep = ErasedUnitReport(
    layouts: [], erased_fields: [], erased_decls: [], spec_reads_verified: 0, refusals: [], field_lookup: fl,
  );
  ErasedLookupCtx(rep:, s_sym: SymId(raw: 100), f_sym:)
}
probe_erased_lookup_o1(ctx: ErasedLookupCtx) -> int =
  if erased_report_is_field_erased(ctx.rep, ctx.s_sym, ctx.f_sym) then 1 else 2;
main() -> int = 1;
"#;

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-check-s2-scale-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in STAGE_PKGS {
            let pdir = sh.join(pkg);
            if !pdir.is_dir() {
                continue;
            }
            for src in zed_files(&pdir)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct BenchOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl BenchOracle {
    fn compile(tag: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_glue(tag, SCALING_GLUE, entries)
    }

    fn compile_with_glue(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("scaling_glue.zed");
        fs::write(&entry, glue)?;
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &pkg)?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty() && resolved.errors.is_empty(),
            "{tag}: parse/resolve err"
        );
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(roots),
        );
        let live_decls: Vec<DeclId> = parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                reach.kept_all_fallback
                    || match parsed.arena.decl(unwrap_decl(&parsed.arena, raw_id)) {
                        Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                            .decl_def(unwrap_decl(&parsed.arena, raw_id))
                            .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                        _ => true,
                    }
            })
            .collect();
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
        validate_module(&module)?;
        let rc_plan = plan_module_rc(&module)?;
        apply_alias_facts(&mut module, &rc_plan);
        verify_rc_balance(&module, &rc_plan)?;
        let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.sym(name)?, rt, args)?)
    }
}

fn build_obligations_src(n: usize) -> String {
    (0..n)
        .map(|i| format!("@ensure(true)\nf{i}(x: int) -> int = x + {i};\n"))
        .collect()
}

fn build_erased_src(n: usize) -> String {
    (0..n)
        .map(|i| format!("@erased(g)\nstruct S{i} {{ g: int, x: int }}\n"))
        .collect()
}

fn measure_pair(
    sh: &BenchOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    small: &OwnedWord,
    large: &OwnedWord,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let args = [[small], [large]];
    let pick = |n: usize| {
        if n == small_n {
            &args[0][..]
        } else {
            &args[1][..]
        }
    };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .jit
            .call_by_name_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_check_s2_scaling] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    Ok(rep)
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    assert!(
        rep.work_ratio <= PREFERRED,
        "{} work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= HARD_CAP, "{} bytes {br:.2}x", rep.name);
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in scaling test");
    Ok(())
}

#[test]
fn scaling_obligations_erased_and_eval_dag_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let dag_n = if cfg!(debug_assertions) { 32 } else { 64 };
    let entries = [
        "bench_parse",
        "probe_obligations_linear",
        "probe_erased_linear",
        "bench_build_dag",
        "probe_eval_dag_linear",
    ];
    let sh = BenchOracle::compile("linear", &entries)?;
    let mut rt = RtContext::default();
    let ob_s = kernel_to_word(&mut rt, &Value::Str(build_obligations_src(small_n)))?;
    let ob_l = kernel_to_word(&mut rt, &Value::Str(build_obligations_src(small_n * 8)))?;
    let pu_s = sh.call_owned(&mut rt, "bench_parse", &[&ob_s])?;
    let pu_l = sh.call_owned(&mut rt, "bench_parse", &[&ob_l])?;
    assert_linear(&measure_pair(
        &sh,
        &mut rt,
        "check_s2_ob",
        "probe_obligations_linear",
        small_n,
        &pu_s,
        &pu_l,
    )?)?;
    let er_s = kernel_to_word(&mut rt, &Value::Str(build_erased_src(small_n)))?;
    let er_l = kernel_to_word(&mut rt, &Value::Str(build_erased_src(small_n * 8)))?;
    let eu_s = sh.call_owned(&mut rt, "bench_parse", &[&er_s])?;
    let eu_l = sh.call_owned(&mut rt, "bench_parse", &[&er_l])?;
    assert_linear(&measure_pair(
        &sh,
        &mut rt,
        "check_s2_er",
        "probe_erased_linear",
        small_n,
        &eu_s,
        &eu_l,
    )?)?;
    let d_s = sh.call_owned(&mut rt, "bench_build_dag", &[&OwnedWord::int(dag_n as i64)])?;
    let d_l = sh.call_owned(
        &mut rt,
        "bench_build_dag",
        &[&OwnedWord::int((dag_n * 8) as i64)],
    )?;
    assert_linear(&measure_pair(
        &sh,
        &mut rt,
        "check_s2_dag",
        "probe_eval_dag_linear",
        dag_n,
        &d_s,
        &d_l,
    )?)?;
    release_all(
        &mut rt,
        vec![ob_s, ob_l, pu_s, pu_l, er_s, er_l, eu_s, eu_l, d_s, d_l],
    )
}

#[test]
fn scaling_erased_field_lookup_constant_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = BenchOracle::compile_with_glue(
        "o1_query",
        O1_QUERY_GLUE,
        &["bench_build_o1_ctx", "probe_erased_lookup_o1"],
    )?;
    let mut rt = RtContext::default();
    let ctx_s = sh.call_owned(
        &mut rt,
        "bench_build_o1_ctx",
        &[&OwnedWord::int(small_n as i64)],
    )?;
    let ctx_l = sh.call_owned(
        &mut rt,
        "bench_build_o1_ctx",
        &[&OwnedWord::int((small_n * 8) as i64)],
    )?;
    let rep = measure_pair(
        &sh,
        &mut rt,
        "check_s2_o1",
        "probe_erased_lookup_o1",
        small_n,
        &ctx_s,
        &ctx_l,
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![ctx_s, ctx_l])
}

#[test]
fn scaling_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "check_s2_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "check_s2_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
