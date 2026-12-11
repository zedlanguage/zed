#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for Shard F5 (`zed/selfhost/check/` Part A):
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver --test r8_delta_sync_check_a_scaling -- --test-threads=1 --nocapture`

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    discover_zed_files, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;
const F6_EXCLUDED: &[&str] = &["elab", "block_check", "gen", "intrinsics", "facet_wire"];
const STAGE_PKGS: &[&str] = &[
    "span", "intern", "hash", "ds", "num", "domains", "syntax", "resolve", "types", "diag", "zir",
    "kernel", "check",
];
static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct CompiledProbe {
    jit: JitModule,
    syms: BTreeMap<String, SymId>,
}

impl CompiledProbe {
    fn compile(tag: &str, glue: &str, fns: &[&str]) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed_chk_a_sc_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        fs::copy(sh.join("zed.manifest"), root.join("zed.manifest"))?;
        for &pkg in STAGE_PKGS {
            for f in discover_zed_files(&sh.join(pkg))? {
                let rel = f.strip_prefix(&sh)?;
                if pkg == "check" && is_excluded_rel(rel) {
                    continue;
                }
                let dst = root.join(rel);
                if let Some(p) = dst.parent() {
                    fs::create_dir_all(p)?;
                }
                fs::copy(&f, dst)?;
            }
        }
        let entry = root.join("bench_driver.zed");
        fs::write(&entry, glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        let _ = fs::remove_dir_all(&root);
        assert!(
            !loaded.has_errors(),
            "[{tag}] {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut syms = BTreeMap::new();
        for &name in fns {
            syms.insert(name.to_owned(), unit.interner.get(name).ok_or(name)?);
        }
        Ok(Self { jit, syms })
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.syms[name], rt, args)?)
    }

    fn call_int(&self, rt: &mut RtContext, name: &str, args: &[&OwnedWord]) -> i64 {
        let Ok(out) = self.jit.call_by_name_owned(self.syms[name], rt, args) else {
            return -1;
        };
        let v = out.as_int().unwrap_or(-1);
        if rt.heap.release(out).is_ok() { v } else { -1 }
    }
}

fn is_excluded_rel(rel: &Path) -> bool {
    let s = rel.to_string_lossy();
    let tail = s.strip_prefix("check/").unwrap_or(&s);
    tail.starts_with("tests_s")
        || F6_EXCLUDED
            .iter()
            .any(|p| tail.starts_with(&format!("{p}/")) || tail == format!("{p}.zed"))
}

fn release_all(rt: &mut RtContext, ws: Vec<OwnedWord>) -> BenchRes {
    for w in ws {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

fn measure_pair(
    probe: &CompiledProbe,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling(
        label,
        small_n,
        3,
        |n| usize::from(n != small_n),
        |&slot| black_box(probe.call_int(rt, fn_name, args[slot])),
    )?;
    eprintln!(
        "[r8_delta_sync_check_a_scaling] {label}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(rep)
}

fn run_linear(
    sh: &CompiledProbe,
    rt: &mut RtContext,
    lbl: &str,
    fn_name: &str,
    n: usize,
    args: [&[&OwnedWord]; 2],
    pref: bool,
) -> BenchRes {
    let r = measure_pair(sh, rt, lbl, fn_name, n, args)?;
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = r.bytes_ratio.ok_or("missing bytes_ratio")?;
    let wlim = if pref { PREFERRED } else { HARD_CAP };
    assert!(
        (!pref || !r.above_preferred) && r.work_ratio <= wlim,
        "{lbl}: work {:.2}x > {wlim:.2}x",
        r.work_ratio
    );
    assert!(br <= HARD_CAP, "{lbl}: bytes {br:.2}x > {HARD_CAP:.2}x");
    Ok(())
}

/// Builds a 60-field recursive struct taint workload with `n` chained sanitize steps (`edca6095c`).
fn build_60_field_recursive_taint_src(n: usize) -> String {
    let mut s = String::with_capacity(2048 + n * 160);
    s.push_str("struct BigRec {\n");
    for f in 0..60 {
        let _ = writeln!(s, "  f{f}: int,");
    }
    s.push_str("  next: BigRec | #nil,\n}\n@sanitizer clean(x: int) -> int = x;\n");
    s.push_str("mk_rec(v: int) -> BigRec = BigRec(\n");
    for f in 0..60 {
        let _ = writeln!(s, "  f{f}: v + {f},");
    }
    s.push_str("  next: #nil,\n);\n");
    for i in 0..n {
        let f = i % 60;
        let _ = writeln!(
            s,
            "step_{i}(r: BigRec) -> BigRec = r with {{ f{f} = clean(r.f{f}) }};"
        );
    }
    s.push_str("main() -> int {\n  r0 = mk_rec(1);\n");
    for i in 0..n {
        let _ = writeln!(s, "  r{} = step_{i}(r{i});", i + 1);
    }
    let _ = writeln!(s, "  r{n}.f0\n}}");
    s
}

const CHECK_A_SCALE_GLUE: &str = r#"//! Scaling probes for synced `check` Part A passes.
import check.effects.idempotent.{idemp_allows_pure_par, idemp_summary_pure};
import check.effects.idempotent_compose.{IdempotentWriteSummary};
import check.stream_ops_types.{stream_op_code};
import check.taint.path_map_a.{intersect_excluded_paths, path_is_excluded, path_str_map_empty, path_str_map_merge_one};
import check.theories.expr.{TheoryBinary, TheoryExpr};
import check.theories.model.{TheoryLaw};
import check.theories_wire.poly.{verify_model_law_concrete};
import check.user_grammar_encode.{encode_zug1};
import diag.text_util.{diag_int_dec};
import intern.interner.{StringInterner, SymId, interner_intern, interner_new};
import span.types.{span_synthetic};
import syntax.user_grammar.ir.{UserGrammarSpec};
import syntax.user_grammar.parse_spec.{parse_user_grammar_spec};
import syntax.user_grammar.verify.{GrammarVerifyReport, verify_user_grammar};

struct AntichainIn { a: [[SymId]], b: [[SymId]], queries: [[SymId]] }
mk_paths(n: int) -> AntichainIn {
  st = loop i {
    initial .a: [[SymId]] = []; initial .b: [[SymId]] = []; initial .q: [[SymId]] = [];
    while i < n;
    a' = a.push([SymId(raw: i * 2 + 1), SymId(raw: (i mod 60) + 1)]);
    b' = b.push(if (i mod 2) == 0 then [SymId(raw: i * 2 + 1)] else [SymId(raw: i * 2 + 2), SymId(raw: 1)]);
    q' = q.push([SymId(raw: i * 2 + 1), SymId(raw: (i mod 60) + 1), SymId(raw: 9)]);
  };
  AntichainIn(a: st.a, b: st.b, queries: st.q)
}
p_taint_antichain(inp: AntichainIn) -> int {
  inter = intersect_excluded_paths(inp.a, inp.b);
  hits = loop i { initial .c = 0; while i < inp.queries.len; c' = c + (if path_is_excluded(inp.a, inp.queries[i] else #outOfBounds -> []) then 1 else 0); }.c;
  pm = loop i { initial .m = path_str_map_empty(); while i < inp.a.len; (m1, _) = path_str_map_merge_one(m, inp.a[i] else #outOfBounds -> [], ["untrusted"]); m' = m1; }.m;
  inter.len + hits + pm.entries.len
}

struct PolyBenchIn { it: StringInterner, law_item: TheoryLaw }
mk_poly_in(n: int) -> PolyBenchIn {
  st = loop i { initial .it = interner_new(); initial .syms: [SymId] = []; while i < n; (it1, s) = interner_intern(it, "v" ++ diag_int_dec(i)); it' = it1; syms' = syms.push(s); };
  s0 = st.syms[0] else #outOfBounds -> SymId(raw: 0);
  lhs = loop { initial i = 1; initial .acc: TheoryExpr = #var(s0); while i < st.syms.len; acc' = #binary(TheoryBinary(op: #add, lhs: acc, rhs: #var(st.syms[i] else #outOfBounds -> s0))); i' = i + 1; }.acc;
  last_s = st.syms[st.syms.len - 1] else #outOfBounds -> s0;
  rhs = loop { initial i = st.syms.len - 2; initial .acc: TheoryExpr = #var(last_s); while i >= 0; acc' = #binary(TheoryBinary(op: #add, lhs: acc, rhs: #var(st.syms[i] else #outOfBounds -> s0))); i' = i - 1; }.acc;
  PolyBenchIn(it: st.it, law_item: TheoryLaw(name: s0, kind: #commutative(s0), binders: st.syms, premises: [], conclusion: #binary(TheoryBinary(op: #eq, lhs:, rhs:)), span: span_synthetic()))
}
p_theories_poly(inp: PolyBenchIn) -> int = match verify_model_law_concrete(inp.law_item, Map(), "int", inp.it) { #proved(_) -> 1, _ -> 0 };

struct ZugIn { it: StringInterner, syms: (SymId, SymId, SymId, SymId), spec_src: Utf8String }
mk_zug_in(n: int) -> ZugIn {
  (i1, s1) = interner_intern(interner_new(), "syntaxError"); (i2, s2) = interner_intern(i1, "pos");
  (i3, s3) = interner_intern(i2, "expected"); (i4, s4) = interner_intern(i3, "none");
  src = loop i { initial .s = ""; while i < n; s' = s ++ "type Tok" ++ diag_int_dec(i) ++ " = Utf8String matching grammar { alpha+ };\n"; }.s;
  ZugIn(it: i4, syms: (s1, s2, s3, s4), spec_src: src)
}
p_zug_encode(inp: ZugIn) -> int = match parse_user_grammar_spec(inp.spec_src) {
  UserGrammarSpec(interner: si, rules: sr, exprs: se, children: sc, facets: sf) -> {
    sp = UserGrammarSpec(interner: si, rules: sr, exprs: se, children: sc, facets: sf);
    match verify_user_grammar(sp) {
      GrammarVerifyReport(mode:, rules:, expr_nullable:, expr_first:, expr_continue:, lr_scc_of_rule:, left_recursive_sccs:, constraints:) -> {
        rep = GrammarVerifyReport(mode:, rules:, expr_nullable:, expr_first:, expr_continue:, lr_scc_of_rule:, left_recursive_sccs:, constraints:);
        match encode_zug1(sp, rep, inp.it, inp.syms) { #none -> -1, bs -> bs.len }
      },
      _ -> -2,
    }
  },
  _ -> -3,
};

mk_o1_summary(n: int) -> IdempotentWriteSummary { _ = n; idemp_summary_pure() }
p_fast_o1(summary: IdempotentWriteSummary) -> int = (if idemp_allows_pure_par(summary, false) then 4 else 0) + stream_op_code(#waveValidateGraph);
main() -> int = 1;
"#;

#[test]
fn scaling_01_taint_60_field_recursive_struct_pipeline_1x_8x() -> BenchRes {
    let rep = check_scaling_fresh(
        "taint_60_field_recursive_struct_rust",
        16,
        3,
        build_60_field_recursive_taint_src,
        |src| {
            let mut it = Interner::new();
            let (p, r, t) =
                check_module_source_with_config(FileId(0), &src, &mut it, CheckConfig::DOT_ASSIGN);
            assert!(p.errors.is_empty() && r.errors.is_empty() && t.diags.error_count() == 0);
            let tt = zed_check::taint::check_typed_unit_taint(&p.arena, &p.top_decls, &r, &t, &it);
            black_box(tt.def_summaries.len())
        },
    )?;
    eprintln!(
        "[r8_delta_sync_check_a_scaling] taint_60_field_recursive_struct_rust: work={:.2}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(rep.work_ratio < HARD_CAP && br < HARD_CAP);
    Ok(())
}

#[test]
fn scaling_02_selfhost_check_a_antichain_poly_zug1_and_o1_fast_path() -> BenchRes {
    let fns = [
        "mk_paths",
        "p_taint_antichain",
        "mk_poly_in",
        "p_theories_poly",
        "mk_zug_in",
        "p_zug_encode",
        "mk_o1_summary",
        "p_fast_o1",
    ];
    let sh = CompiledProbe::compile("check_a_scale", CHECK_A_SCALE_GLUE, &fns)?;
    let mut rt = RtContext::default();
    let cases = [
        (
            "selfhost_taint_60f_antichain",
            "mk_paths",
            "p_taint_antichain",
            64,
            false,
        ),
        (
            "selfhost_theories_poly",
            "mk_poly_in",
            "p_theories_poly",
            32,
            true,
        ),
        (
            "selfhost_zug1_encode",
            "mk_zug_in",
            "p_zug_encode",
            16,
            false,
        ),
    ];
    for &(lbl, mk, pr, n, pref) in &cases {
        let s = sh.call_owned(&mut rt, mk, &[&OwnedWord::int(n as i64)])?;
        let l = sh.call_owned(&mut rt, mk, &[&OwnedWord::int((n * 8) as i64)])?;
        run_linear(&sh, &mut rt, lbl, pr, n, [&[&s][..], &[&l][..]], pref)?;
        release_all(&mut rt, vec![s, l])?;
    }
    let o1_s = sh.call_owned(&mut rt, "mk_o1_summary", &[&OwnedWord::int(16)])?;
    let o1_l = sh.call_owned(&mut rt, "mk_o1_summary", &[&OwnedWord::int(128)])?;
    let r_o1 = measure_pair(
        &sh,
        &mut rt,
        "selfhost_check_a_o1_fast_path",
        "p_fast_o1",
        16,
        [&[&o1_s][..], &[&o1_l][..]],
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![o1_s, o1_l])
}

#[test]
fn scaling_03_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "check_a_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 17 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "check_a_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "check_a_neg_sublinear",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 5).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |a, &x| a.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
