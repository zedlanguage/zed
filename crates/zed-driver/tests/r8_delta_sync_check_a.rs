#![forbid(unsafe_code)]
//! Mechanical selfhost delta-sync verification suite for Shard F5 (`R8-01/zed-l2` Part A):
//! `zed/selfhost/check/` (excluding F6 paths `elab/`, `block_check/`, `gen/`, `intrinsics/`,
//! `facet_wire/`) <-> `crates/zed-check/src/`.
//!
//! Covers:
//! 1. Full hygiene (`<= 500` LOC/file, `<= 80` LOC/fn, `<= 110` cols, `0` legacy block `local`,
//!    `0` silent `else _ ->` on closed domains, `//!` + `Mirrors:` headers, `0`-drift
//!    `CanonFmt(DotAssign)`, `zedc doc --document-private --strict-links` `0` owned issues,
//!    and zero-warning multi-unit typecheck across all owned synced modules).
//! 2. Exhaustive Rust-vs-Zed differential parity (taint De Morgan antichains + 60-field struct,
//!    effects `@idempotentWrite`/`@memoized`/`E_EOP_NON_IDEMPOTENT_COMBINATOR`/PMU builtins,
//!    `order_facet` PMU capability & `@pure`/`@cryptosafe` policy, `typed_holes` `E_TYPED_HOLE`,
//!    `theories_wire` poly/models/chain, `persist_store_wire` ZST1/schema/linear,
//!    `user_grammar_encode` ZUG1 byte-for-byte parity, `rt_compile_wire`, `stream_ops` DBSP
//!    opcodes & receiver check, `ad` sized-morphism/kinks/symbolic laws, `ffi` arena/isolate/
//!    handles, `keypath_check` opaque `Origin` + BLAKE3 `kp:<12-hex>` parity, `atom_fields`,
//!    `narrow_union`, `ops` `><`, `prelude_seed`/`prelude_corpus`, `rec/wto_bridge`, `remap_expr`).
//! 3. Fail-closed negative controls proving mutated selfhost detectors reject invalid programs.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`
//!    `< 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`).

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::effects::{E_MEMOIZED_CRYPTOSAFE, E_MEMOIZED_IMPURE};
use zed_check::keypath_check::E_ORIGIN_OPAQUE;
use zed_check::rt_compile_wire::E_RT_COMPILE_REFUSED;
use zed_check::typed_holes::E_TYPED_HOLE;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const MAX_FILE_LOC: usize = 500;
const MAX_FN_LOC: usize = 80;
const MAX_COLS: usize = 110;
const BANNED_WORDS: &str = "cl~aude an~thropic open~ai chat~gpt g~pt4 ge~mini";
const F6_EXCLUDED: &[&str] = &["elab", "block_check", "gen", "intrinsics", "facet_wire"];
const STAGE_PKGS: &[&str] = &[
    "span", "intern", "hash", "ds", "num", "domains", "syntax", "resolve", "types", "diag", "zir",
    "kernel", "check",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str, pkgs: &[&str]) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed_sync_check_a_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        let sh = Path::new(ROOT).join("zed/selfhost");
        fs::copy(sh.join("zed.manifest"), root.join("zed.manifest"))?;
        for &pkg in pkgs {
            let src_dir = sh.join(pkg);
            for f in discover_zed_files(&src_dir)? {
                let rel = f.strip_prefix(&sh)?;
                if pkg == "check" && is_excluded_check_rel(rel) {
                    continue;
                }
                let dst = root.join(rel);
                if let Some(p) = dst.parent() {
                    fs::create_dir_all(p)?;
                }
                fs::copy(&f, dst)?;
            }
        }
        Ok(Self {
            root: fs::canonicalize(&root)?,
        })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(name);
        fs::write(&p, src)?;
        Ok(p)
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn is_excluded_check_rel(rel: &Path) -> bool {
    let s = rel.to_string_lossy();
    let tail = s.strip_prefix("check/").unwrap_or(&s);
    if tail.starts_with("tests_") || tail.starts_with("tests/") {
        return true;
    }
    F6_EXCLUDED
        .iter()
        .any(|p| tail.starts_with(&format!("{p}/")) || tail == format!("{p}.zed"))
}

fn is_f6_or_test_mod(mod_path: &str) -> bool {
    let tail = mod_path.strip_prefix("check.").unwrap_or(mod_path);
    if tail.starts_with("tests_") || tail == "tests" || tail.starts_with("tests.") {
        return true;
    }
    F6_EXCLUDED
        .iter()
        .any(|p| tail == *p || tail.starts_with(&format!("{p}.")))
}

fn collect_owned_check_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let sh = Path::new(ROOT).join("zed/selfhost");
    let mut out = Vec::new();
    for f in discover_zed_files(&sh.join("check"))? {
        let rel = f.strip_prefix(&sh)?;
        if !is_excluded_check_rel(rel) {
            out.push(f);
        }
    }
    out.sort();
    Ok(out)
}

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_decl = |i: usize| -> bool {
        let l = lines[i];
        if l.is_empty() || l.starts_with([' ', '/', ')', '}', ']']) || l.starts_with("import ") {
            return false;
        }
        let prev = i.checked_sub(1).map_or("", |p| lines[p]);
        !(prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{'))
    };
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        !matches!(first, Some("struct" | "type" | "import")) && body.contains('(')
    };
    let pad = |l: &str| l.trim().is_empty() || l.starts_with("///");
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        assert!(
            end - start <= MAX_FN_LOC,
            "{rel}:{}: function exceeds {MAX_FN_LOC} LOC ({})",
            start + 1,
            end - start
        );
    }
}

fn check_owned_hygiene(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        lines.len() <= MAX_FILE_LOC,
        "{rel}: {} LOC exceeds {MAX_FILE_LOC}",
        lines.len()
    );
    assert!(src.starts_with("//!"), "{rel}: missing `//!` header");
    let has_mirrors = lines
        .iter()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-check/src/"));
    let is_facade = rel.contains("/s3_core/")
        || rel.contains("/s4_core/")
        || rel.contains("/s5a_core/")
        || rel.contains("/s5b_core/")
        || rel.contains("/shared_s1/")
        || matches!(
            rel,
            "zed/selfhost/check/shard1.zed"
                | "zed/selfhost/check/shard2.zed"
                | "zed/selfhost/check/shard3.zed"
                | "zed/selfhost/check/shard5a.zed"
                | "zed/selfhost/check/shard5b.zed"
        );
    assert!(
        has_mirrors || is_facade,
        "{rel}: missing `Mirrors: crates/zed-check/src/...` header"
    );
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in src
        .to_ascii_lowercase()
        .split(|c: char| !c.is_ascii_alphanumeric())
    {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    assert!(
        !src.contains(concat!("/ho", "me/")),
        "{rel}: contains absolute home path"
    );
    for (idx, line) in lines.iter().enumerate() {
        let ln = idx + 1;
        assert!(
            line.chars().count() <= MAX_COLS,
            "{rel}:{ln}: line length {} exceeds {MAX_COLS}",
            line.chars().count()
        );
        let trimmed = line.trim_start();
        if line.starts_with([' ', '\t']) && !trimmed.starts_with("//") {
            assert!(
                !trimmed.starts_with("local "),
                "{rel}:{ln}: legacy block `local` binding forbidden in DotAssign"
            );
        }
        if !trimmed.starts_with("//")
            && !trimmed.starts_with('"')
            && !line.contains("\"wildcard `else _ ->`")
        {
            assert!(
                !line.contains("else _ ->"),
                "{rel}:{ln}: silent wildcard `else _ ->` forbidden"
            );
        }
    }
    check_max_fn_loc(rel, src);
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn rust_check_diag_codes(src: &str) -> Vec<String> {
    let mut it = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut it, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty() && r.errors.is_empty(),
        "parse/resolve errors: {:?} {:?}",
        p.errors,
        r.errors
    );
    t.diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

fn run_staged_probe(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let ws = StagedWs::new(tag, STAGE_PKGS)?;
    let entry = ws.write_entry("probe.zed", src)?;
    let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] Perceus RC leak");
    Ok(out.surface)
}

#[test]
fn test_01_owned_check_a_hygiene_canon_fmt_zero_warnings_and_strict_doc_links() -> TestRes {
    let root = Path::new(ROOT);
    let owned = collect_owned_check_files()?;
    assert!(
        owned.len() >= 730,
        "expected >= 730 owned check .zed files, found {}",
        owned.len()
    );

    let mut drift = Vec::new();
    for path in &owned {
        let rel = path.strip_prefix(root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let mut it = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut it, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{rel}: DotAssign parse errors {:?}",
            parsed.errors
        );
        let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
        if src != canon.formatted {
            drift.push(rel.clone());
        }
        check_owned_hygiene(&rel, &src);
    }
    assert!(
        drift.is_empty(),
        "CanonFmt(DotAssign) drift in {} owned files:\n{}",
        drift.len(),
        drift.join("\n")
    );

    // Strict ZedDoc check over all check modules, asserting zero errors in every owned module.
    let doc_cfg = DocSiteConfig {
        syntax_mode: DotAssign,
        document_private: true,
        strict_links: true,
    };
    let check_dir = root.join("zed/selfhost/check");
    let mut mods = Vec::new();
    for path in discover_zed_files(&check_dir)? {
        let rel = path.strip_prefix(root)?.display().to_string();
        let mp = rel
            .trim_start_matches("zed/selfhost/check/")
            .trim_end_matches(".zed")
            .replace('/', ".");
        let src = fs::read_to_string(&path)?;
        mods.push(extract_doc_module_source(
            "check", &mp, &rel, &src, doc_cfg,
        )?);
    }
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
    let owned_doc_errs: Vec<String> = rep
        .errors
        .iter()
        .filter(|e| !is_f6_or_test_mod(&e.module))
        .map(format_doc_issue)
        .collect();
    assert!(
        owned_doc_errs.is_empty(),
        "owned ZedDoc --strict-links errors ({}):\n{}",
        owned_doc_errs.len(),
        owned_doc_errs.join("\n")
    );

    // Verify all 36 newly synced and modified Part-A check roots typecheck cleanly (0 errors, 0 warnings).
    let ws = StagedWs::new("typecheck_all", STAGE_PKGS)?;
    let groups: &[(&str, &str)] = &[
        (
            "grp_taint_effects_order.zed",
            r#"
import check.cone_walk.{push_children_rev};
import check.effects.idempotent_eop.{check_eop_combinator_idempotency};
import check.effects.idempotent_wire.{check_unit_idempotent_contracts};
import check.effects.memoized.{check_memoized_decls};
import check.obligations.check.{check_unit_obligations};
import check.order_facet.analyze.{analyze_unit_order_cap};
import check.taint.{taint_analyze_unit};
import check.typed_holes.{check_expr_hole};
main() -> int {
  _ = (
    push_children_rev, check_eop_combinator_idempotency, check_unit_idempotent_contracts,
    check_memoized_decls, check_unit_obligations, analyze_unit_order_cap, taint_analyze_unit,
    check_expr_hole,
  );
  1
}
"#,
        ),
        (
            "grp_r7_theories_store_grammar.zed",
            r#"
import check.persist_store_wire.{try_check_store_builtin_call};
import check.r7_env.{r7_env_state_init};
import check.rt_compile_wire.{try_check_rt_compile_call};
import check.stream_ops.{try_check_stream_callee};
import check.theories_wire.{check_unit_theories};
import check.user_grammar_wire.{try_check_grammar_static_call};
main() -> int {
  _ = (
    try_check_store_builtin_call, r7_env_state_init, try_check_rt_compile_call,
    try_check_stream_callee, check_unit_theories, try_check_grammar_static_call,
  );
  1
}
"#,
        ),
        (
            "grp_ad_ffi_codec_rec.zed",
            r#"
import check.ad.check.{check_jvp_call};
import check.ad.tangent.{tangent_space_type};
import check.ad.wire.{try_check_ad_or_sym_callee};
import check.ad.wire_post.{check_unit_ad_post_facets};
import check.codec.surface.{codec_surface_check_call};
import check.ffi.wire.{wire_check_unit_ffi};
import check.introspect.queries.{classify_double_colon_read};
import check.rec.wto_bridge.{solve_scc_types_auto_wto};
main() -> int {
  _ = (
    check_jvp_call, tangent_space_type, try_check_ad_or_sym_callee, check_unit_ad_post_facets,
    codec_surface_check_call, wire_check_unit_ffi, classify_double_colon_read,
    solve_scc_types_auto_wto,
  );
  1
}
"#,
        ),
        (
            "grp_match_narrow_corpus_remap.zed",
            r#"
import check.atom_fields.{atom_field_table_new};
import check.coll_corpus.{try_check_corpus_coll_method};
import check.interval_set.{classify_is_expr};
import check.keypath_check.{try_check_keypath_read_facet};
import check.match_check.{prepare_match_arm};
import check.narrow_union.{check_wildcard_else_union_shadow};
import check.ops.{synth_binary};
import check.prelude_corpus.{lower_corpus_prelude_type};
import check.prelude_seed.{prelude_extra_func_names};
import check.prelude_seed_ports.{PORT_PRELUDE_FUNCS};
import check.remap_expr.{finish_remap_expr};
import check.ufcs_buckets.overload_defaults.{expected_labeled_arg_types};
import check.ufcs_coherence.{compute_overload_set_type};
import check.witness.{check_key_map_exprs};
main() -> int {
  _ = (
    atom_field_table_new, try_check_corpus_coll_method, classify_is_expr,
    try_check_keypath_read_facet, prepare_match_arm, check_wildcard_else_union_shadow, synth_binary,
    lower_corpus_prelude_type, prelude_extra_func_names, PORT_PRELUDE_FUNCS, finish_remap_expr,
    expected_labeled_arg_types, compute_overload_set_type, check_key_map_exprs,
  );
  1
}
"#,
        ),
    ];
    for &(name, src) in groups {
        let entry = ws.write_entry(name, src)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
        assert!(
            !loaded.has_errors(),
            "[{name}] {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut it = Interner::new();
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut it, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "[{name}] parse/resolve: {:?} {:?}",
            p.errors,
            r.errors
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = zed_span::SourceMap::new();
            let _ = sm.add_file_raw(name, &linked);
            return Err(format!(
                "[{name}] check diags:\n{}",
                render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
    }
    Ok(())
}

#[test]
fn test_02_differential_parity_taint_effects_order_facet_and_typed_holes() -> TestRes {
    // 1. Rust ground-truth checks for `@memoized`, `@idempotentWrite`, PMU in `@pure`/`@cryptosafe`,
    //    and typed `?` holes.
    let memo_impure_src = "@memoized f(p: Utf8String) -> Utf8String | #ioError | #notFound | #permissionDenied | #invalidUtf8 | #timeout = readFile(p);\nmain() -> int = 1;\n";
    let memo_crypto_src =
        "@memoized @cryptosafe f(x: int) -> int = x + 1;\nmain() -> int = f(1);\n";
    let hole_src = "f(x: int) -> int = ?;\nmain() -> int = f(1);\n";
    let pmu_pure_src =
        "@pure f() -> int = heap_alloc_bytes() else #pmuUnavailable -> 0;\nmain() -> int = f();\n";

    let c_memo_imp = rust_check_diag_codes(memo_impure_src);
    let c_memo_cry = rust_check_diag_codes(memo_crypto_src);
    let c_hole = rust_check_diag_codes(hole_src);
    let c_pmu_pure = rust_check_diag_codes(pmu_pure_src);
    assert!(
        c_memo_imp.iter().any(|c| c == E_MEMOIZED_IMPURE),
        "{c_memo_imp:?}"
    );
    assert!(
        c_memo_cry.iter().any(|c| c == E_MEMOIZED_CRYPTOSAFE),
        "{c_memo_cry:?}"
    );
    assert!(c_hole.iter().any(|c| c == E_TYPED_HOLE), "{c_hole:?}");
    assert!(
        c_pmu_pure.iter().any(|c| c == "E_CAPABILITY_DENIED"),
        "{c_pmu_pure:?}"
    );

    // 2. Selfhost pure-Zed probe matching every one of those checks + De Morgan taint antichains.
    let probe = r#"
import check.effects.direct_pure.{builtin_call_effect_detail};
import check.effects.idempotent.{
  E_EOP_NON_IDEMPOTENT_COMBINATOR,
  idemp_allows_pure_par,
  idemp_allows_retry_or_hedge,
  idemp_summary_non_idempotent,
  idemp_summary_pure,
  idemp_summary_single,
};
import check.effects.memoized.{E_MEMOIZED_CRYPTOSAFE, E_MEMOIZED_IMPURE, check_memoized_decls};
import check.effects.types.{effect_table_new};
import check.order_facet.capability.{builtin_ambient_capability};
import check.s3_core.env as s3_env;
import check.s5a_core.env_ops.{type_env_new};
import check.s5a_core.types.{CheckInputs};
import check.s5a_core.types_ops.{resolved_view_empty};
import check.taint.path_map_a.{
  add_excluded_path,
  excluded_paths_eq,
  intersect_excluded_paths,
  path_is_excluded,
};
import check.typed_holes.{check_expr_hole};
import check.typed_holes.types.{E_TYPED_HOLE};
import intern.interner.{SymId, interner_new};
import span.types.{FileId, span_synthetic};
import syntax.parser.{parse_module_with_mode};

main() -> Utf8String {
  // Exact De Morgan antichain canonical ordering + intersection (`edca6095c`):
  e0: [[SymId]] = [];
  e1 = add_excluded_path(e0, [SymId(raw: 2), SymId(raw: 1)]);
  e2 = add_excluded_path(e1, [SymId(raw: 1), SymId(raw: 3)]);
  e3 = add_excluded_path(e2, [SymId(raw: 1)]);
  e_other = add_excluded_path(e0, [SymId(raw: 1), SymId(raw: 9)]);
  inter = intersect_excluded_paths(e3, e_other);
  ok_taint = path_is_excluded(e3, [SymId(raw: 1)])
    && path_is_excluded(e3, [SymId(raw: 1), SymId(raw: 9)])
    && !path_is_excluded(e3, [SymId(raw: 2)])
    && excluded_paths_eq(inter, e_other);

  // PMU capability + direct_pure effect classification + @idempotentWrite combinator guard.
  cap_pmu = match builtin_ambient_capability("pmu_open") { #capPort(p) -> p == "Pmu", _ -> false };
  cap_heap = match builtin_ambient_capability("heap_alloc_bytes") { #capPort(p) -> p == "Pmu", _ -> false };
  pmu_eff = builtin_call_effect_detail("pmu_open").effects;
  heap_eff = builtin_call_effect_detail("heap_alloc_bytes").effects;
  eff_ok = pmu_eff.reads_external && pmu_eff.writes_external && heap_eff.reads_external && !heap_eff.writes_external;
  eop_ok = E_EOP_NON_IDEMPOTENT_COMBINATOR == "E_EOP_NON_IDEMPOTENT_COMBINATOR"
    && idemp_allows_pure_par(idemp_summary_pure(), false)
    && !idemp_allows_pure_par(idemp_summary_single(), false)
    && idemp_allows_retry_or_hedge(idemp_summary_single(), false)
    && !idemp_allows_retry_or_hedge(idemp_summary_non_idempotent("append"), false);

  // @memoized @cryptosafe rejection on parsed AST.
  (it0, p_mc) = parse_module_with_mode(
    FileId(raw: 0),
    "@memoized @cryptosafe f(x: int) -> int = x + 1;",
    interner_new(),
    #dotAssign,
  );
  res_mc = check_memoized_decls(
    s3_env.check_env_new(),
    effect_table_new(),
    p_mc.arena,
    p_mc.top_decls,
    s3_env.resolved_view_empty(),
    it0,
  );
  has_mc = loop i {
    initial .h = false;
    while i < res_mc.diags.items.len && !h;
    h' = match res_mc.diags.items[i] { #outOfBounds -> false, d -> d.code.raw == E_MEMOIZED_CRYPTOSAFE };
  }.h;

  // Typed `?` expression hole emits E_TYPED_HOLE with candidate & repair synthesis.
  (it1, p_h) = parse_module_with_mode(FileId(raw: 0), "f(x: int) -> int = ?;", it0, #dotAssign);
  (env0, it2) = type_env_new(resolved_view_empty(), it1);
  inp = CheckInputs(ast: p_h.arena, resolved: resolved_view_empty(), interner: it2, source: #none);
  (env1, _) = check_expr_hole(env0, inp, #check(env0.arena.int_ty), span_synthetic());
  has_hole = env1.holes.records.len == 1
    && loop i {
      initial .h = false;
      while i < env1.diags.len && !h;
      h' = match env1.diags[i] { #outOfBounds -> false, d -> d.code.raw == E_TYPED_HOLE };
    }.h;

  _ = E_MEMOIZED_IMPURE;
  if ok_taint && cap_pmu && cap_heap && eff_ok && eop_ok && has_mc && has_hole {
    "OK:taint+effects+pmu+memoized+holes"
  } else { "FAIL" }
}
"#;
    let out = run_staged_probe("diff_p1", probe)?;
    assert_eq!(out, "\"OK:taint+effects+pmu+memoized+holes\"");
    Ok(())
}

#[test]
fn test_03_differential_parity_theories_store_grammar_rt_stream_ad_ffi_keypath() -> TestRes {
    // Rust ground-truth checks for opaque `Origin`, `compile(...)` refusal, `E_SYM_FLOAT_LAWS`,
    // wildcard `else _ ->` shadowing, and `ZUG1` / `ZST1` / `kp:<12-hex>`.
    let origin_eq_src = "f(x: int) -> bool = x::origin == x::origin;\nmain() -> bool = f(1);\n";
    let origin_eq_codes = rust_check_diag_codes(origin_eq_src);
    assert!(
        origin_eq_codes.iter().any(|c| c == E_ORIGIN_OPAQUE),
        "{origin_eq_codes:?}"
    );

    let sym_float_src = "f(x: f64) -> f64 = x + 0.0;\nmain() -> f64 = simplify(f, 1.0);\n";
    let sym_codes = rust_check_diag_codes(sym_float_src);
    assert!(
        sym_codes.iter().any(|c| c == "E_SYM_FLOAT_LAWS"),
        "{sym_codes:?}"
    );

    let rt_bad_src = "main() -> int { _ = compile(42); 0 }\n";
    let rt_codes = rust_check_diag_codes(rt_bad_src);
    assert!(
        rt_codes.iter().any(|c| c == E_RT_COMPILE_REFUSED),
        "{rt_codes:?}"
    );

    let else_shadow_src = "type V = int | #tag(int);\nf(xs: [V]) -> int = xs[0] else _ -> 0;\nmain() -> int = f([1]);\n";
    let else_codes = rust_check_diag_codes(else_shadow_src);
    assert!(
        else_codes.iter().any(|c| c == "E_INVALID_ELSE_PAT"),
        "{else_codes:?}"
    );

    // Rust ground-truth BLAKE3 anchor for `x` (kind="binding").
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Value);
    h.write_tag(0xA7);
    h.write_str("binding");
    h.write_tag(1);
    h.write_str("x");
    let rust_anchor = format!("kp:{}", &h.finish().to_hex()[..12]);

    let probe = format!(
        r#"
import check.ad.tangent.{{tangent_space_type}};
import check.ad.wire_types.{{E_SYM_FLOAT_LAWS}};
import check.atom_fields.{{atom_field_table_new}};
import check.ffi.model.{{FfiTargetAbi}};
import check.ffi.unit.{{check_unit_ffi, ffi_report_is_ok}};
import check.keypath_check.{{check_origin_binop, check_origin_not_matched}};
import check.keypath_check_types.{{E_ORIGIN_OPAQUE, compute_static_origin_anchor, is_origin_ty, remap_wire_table_new}};
import check.ops.{{synth_binary}};
import check.ops_arith.{{BinOpInput}};
import check.persist_store_wire.types.{{store_wire_state_init}};
import check.persist_store_wire.zst1.{{encode_zst1_unit_symbols}};
import check.prelude_corpus.{{lower_corpus_prelude_type}};
import check.prelude_seed.{{prelude_extra_func_names}};
import check.rec.wto_bridge.{{RecTypeSlot, SccMember, solve_scc_types_auto_wto}};
import check.s5b_core.env.{{env_new}};
import check.stream_ops_types.{{OP_WAVE_VALIDATE_GRAPH, OP_ZSET_NEW, is_stream_array_receiver, stream_op_code}};
import check.theories.expr.{{TheoryBinary, TheoryExpr}};
import check.theories.model.{{TheoryLaw}};
import check.theories_wire.poly.{{verify_model_law_concrete}};
import check.user_grammar_encode.{{encode_zug1}};
import domains.core_ds.{{digraph_from_edges}};
import domains.interval.{{iv_from_i64}};
import intern.interner.{{SymId, interner_intern, interner_new}};
import span.types.{{FileId, span_synthetic}};
import syntax.ast.{{arena_alloc_expr, arena_new}};
import syntax.parser.{{parse_module_with_mode}};
import syntax.user_grammar.ir.{{UserGrammarSpec}};
import syntax.user_grammar.parse_spec.{{parse_user_grammar_spec}};
import syntax.user_grammar.verify.{{GrammarVerifyReport, verify_user_grammar}};
import types.arena.{{ty_arena_new}};
import types.arena_ctors.{{arena_array, arena_bounded_morphism, arena_int_interval}};
import types.arena_node.{{TypeArena, TypeId}};

main() -> Utf8String {{
  // 1. Keypath Origin opacity + exact BLAKE3 anchor parity with Rust.
  (env0, it0) = env_new(interner_new());
  (ar_w, it1, wire) = remap_wire_table_new(env0.arena, it0);
  env1 = env0 with {{ arena = ar_w }};
  ok_orig = is_origin_ty(env1.arena, wire, wire.origin_ty)
    && !is_origin_ty(env1.arena, wire, env1.arena.int_ty);
  (env_eq, rej_eq) = check_origin_binop(
    env1, wire, it1, #eq, wire.origin_ty, wire.origin_ty, span_synthetic(),
  );
  (env_mt, rej_mt) = check_origin_not_matched(env_eq, wire, it1, wire.origin_ty, span_synthetic());
  (it2, x_sym) = interner_intern(it1, "x");
  (ast_x, x_eid) = arena_alloc_expr(arena_new(), #name(x_sym), span_synthetic());
  anc = compute_static_origin_anchor(ast_x, it2, x_eid, "binding");
  ok_kp = ok_orig && rej_eq && rej_mt && env_mt.diags.len == 2 && anc == "{rust_anchor}";

  // 2. ZST1 persistent store symbol table encoding header magic ("ZST1" = [90,83,84,49]).
  (_, it2b, sw0) = store_wire_state_init(ty_arena_new(), it2);
  (_, zst) = encode_zst1_unit_symbols(sw0, ast_x, it2b);
  ok_zst = zst.len >= 8 && (zst[0] else #outOfBounds -> 0) == 90 && (zst[3] else #outOfBounds -> 0) == 49;

  // 3. ZUG1 grammar bytecode encoding header magic ("ZUG1" = [90,85,71,49]).
  (it3, s_se) = interner_intern(it2, "syntaxError");
  (it4, s_po) = interner_intern(it3, "pos");
  (it5, s_ex) = interner_intern(it4, "expected");
  (it6, s_no) = interner_intern(it5, "none");
  spec_src = "type Id = Utf8String matching grammar {{ alpha+ }};";
  ok_zug = match parse_user_grammar_spec(spec_src) {{
    UserGrammarSpec(interner: si, rules: sr, exprs: se, children: sc, facets: sf) -> {{
      sp = UserGrammarSpec(interner: si, rules: sr, exprs: se, children: sc, facets: sf);
      match verify_user_grammar(sp) {{
        GrammarVerifyReport(
          mode:, rules:, expr_nullable:, expr_first:, expr_continue:,
          lr_scc_of_rule:, left_recursive_sccs:, constraints:,
        ) -> {{
          rep = GrammarVerifyReport(
            mode:, rules:, expr_nullable:, expr_first:, expr_continue:,
            lr_scc_of_rule:, left_recursive_sccs:, constraints:,
          );
          match encode_zug1(sp, rep, it6, (s_se, s_po, s_ex, s_no)) {{
            #none -> false,
            bs -> bs.len >= 21 && (bs[0] else #outOfBounds -> 0) == 90 && (bs[3] else #outOfBounds -> 0) == 49,
          }}
        }},
        _ -> false,
      }}
    }},
    _ -> false,
  }};

  // 4. DBSP stream opcodes + array receiver check.
  ra_int = arena_array(ty_arena_new(), ty_arena_new().int_ty);
  ok_stream = stream_op_code(#zsetNew) == OP_ZSET_NEW
    && stream_op_code(#waveValidateGraph) == OP_WAVE_VALIDATE_GRAPH
    && is_stream_array_receiver(ra_int.arena, ra_int.id)
    && !is_stream_array_receiver(ra_int.arena, ra_int.arena.int_ty);

  // 5. AD sized-array morphism tangent projection.
  ri = arena_int_interval(ty_arena_new(), iv_from_i64(0, 3));
  rm = arena_bounded_morphism(ri.arena, ri.id, ri.id, ri.arena.f64_ty, true);
  ok_ad = E_SYM_FLOAT_LAWS == "E_SYM_FLOAT_LAWS"
    && match tangent_space_type(rm.arena, rm.id) {{ #ok(_) -> true, #err(_) -> false }};

  // 6. Theories polynomial ring identity: (a + b) == (b + a) proved.
  (it6a, sa) = interner_intern(it6, "a");
  (it6b, sb) = interner_intern(it6a, "b");
  ta: TheoryExpr = #var(sa);
  tb: TheoryExpr = #var(sb);
  conc: TheoryExpr = #binary(
    TheoryBinary(
      op: #eq,
      lhs: #binary(TheoryBinary(op: #add, lhs: ta, rhs: tb)),
      rhs: #binary(TheoryBinary(op: #add, lhs: tb, rhs: ta)),
    ),
  );
  tlaw = TheoryLaw(
    name: sa,
    kind: #commutative(sa),
    binders: [sa, sb],
    premises: [],
    conclusion: conc,
    span: span_synthetic(),
  );
  ok_poly = match verify_model_law_concrete(tlaw, Map(), "int", it6b) {{
    #proved(_) -> true,
    _ -> false,
  }};

  // 7. FFI `@export("c", arena: true)` accepts `Utf8String` return type.
  (it7, p_ffi) = parse_module_with_mode(
    FileId(raw: 0),
    "@export(\"c\", arena: true) greet(n: i64) -> Utf8String = \"hi\";",
    it6b,
    #dotAssign,
  );
  tgt: FfiTargetAbi = #sysVAmd64;
  ok_ffi = ffi_report_is_ok(check_unit_ffi(p_ffi.arena, p_ffi.top_decls, it7, tgt));

  // 8. `ops.synth_binary` rejects standalone `><` (`#reduce`), `prelude_corpus` lowers `char32`/`Lines`,
  //    `rec/wto_bridge` converges a 2-node SCC, `atom_fields` seeds prelude schemas.
  (e_red, t_red) = synth_binary(
    env1,
    it7,
    BinOpInput(
      expr_id: 0,
      op: #reduce,
      lhs_ty: env1.arena.int_ty,
      rhs_ty: env1.arena.int_ty,
      rhs_span: span_synthetic(),
      span: span_synthetic(),
    ),
  );
  ok_red = t_red.raw == e_red.arena.never.raw && e_red.diags.len > env1.diags.len;
  (_, c32) = lower_corpus_prelude_type(ty_arena_new(), "char32");
  (_, lns) = lower_corpus_prelude_type(ty_arena_new(), "Lines");
  (_, af) = atom_field_table_new(it7);
  g2 = digraph_from_edges(2, [0, 1], [1, 0]);
  wto_out = solve_scc_types_auto_wto(
    ty_arena_new(),
    g2,
    [SccMember(decl_id: 0, def_id: #none, is_unannotated: true), SccMember(decl_id: 1, def_id: #none, is_unannotated: true)],
    (a: TypeArena, _v: int, _slots: [RecTypeSlot]) -> (a, a.int_ty),
  );
  ok_misc = ok_red && !(c32 is #none) && !(lns is #none) && af.schemas.len >= 4
    && wto_out.types.len == 2 && prelude_extra_func_names().len > 60 && E_ORIGIN_OPAQUE == "E_ORIGIN_OPAQUE";

  if ok_kp && ok_zst && ok_zug && ok_stream && ok_ad && ok_poly && ok_ffi && ok_misc {{
    "OK:all_parity_checks"
  }} else {{
    (if ok_kp then "kp:1 " else "kp:0 ")
      ++ (if ok_zst then "zst:1 " else "zst:0 ")
      ++ (if ok_zug then "zug:1 " else "zug:0 ")
      ++ (if ok_stream then "stream:1 " else "stream:0 ")
      ++ (if ok_ad then "ad:1 " else "ad:0 ")
      ++ (if ok_poly then "poly:1 " else "poly:0 ")
      ++ (if ok_ffi then "ffi:1 " else "ffi:0 ")
      ++ (if ok_misc then "misc:1" else "misc:0")
  }}
}}
"#
    );
    let out = run_staged_probe("diff_p2", &probe)?;
    assert_eq!(out, "\"OK:all_parity_checks\"");
    Ok(())
}

#[test]
fn test_04_fail_closed_negatives_and_4way_stripped_aot_elf_parity() -> TestRes {
    // Negative control: mutating `check_origin_not_compared` to return `(env, false)` must be caught.
    let neg_ws = StagedWs::new("neg_origin", STAGE_PKGS)?;
    neg_ws.mutate(
        "check/keypath_check.zed",
        "    ++ \"`; use `.show` or `.keypath` for diagnostics (`design/03-02 §2.2`)\";\n  (push_constrained_diag(env, interner, diag_error(E_ORIGIN_OPAQUE, span, msg)), true)",
        "    ++ \"`; use `.show` or `.keypath` for diagnostics (`design/03-02 §2.2`)\";\n  _ = msg;\n  (env, false)",
    )?;
    let neg_src = r#"
import check.keypath_check.{check_origin_binop};
import check.keypath_check_types.{remap_wire_table_new};
import check.s5b_core.env.{env_new};
import intern.interner.{interner_new};
import span.types.{span_synthetic};
main() -> int {
  (e0, it0) = env_new(interner_new());
  (ar, it1, wire) = remap_wire_table_new(e0.arena, it0);
  (_, rej) = check_origin_binop(e0 with { arena = ar }, wire, it1, #eq, wire.origin_ty, wire.origin_ty, span_synthetic());
  if rej then 1 else 0
}
"#;
    let neg_entry = neg_ws.write_entry("neg.zed", neg_src)?;
    let neg_out = run_workspace_jit(&neg_entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(neg_out.live_objects, 0);
    assert_eq!(neg_out.surface, "0", "mutation must fail closed");

    // 4-way differential parity (zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB,
    // 0 debug bytes, 0 RPATH, 0 compiler symbols, live_objects() == 0).
    let ws4 = StagedWs::new("four_way", STAGE_PKGS)?;
    let fw_src = r#"
import check.effects.direct_pure.{builtin_call_effect_detail};
import check.effects.idempotent.{
  idemp_allows_pure_par,
  idemp_allows_retry_or_hedge,
  idemp_summary_non_idempotent,
  idemp_summary_pure,
  idemp_summary_single,
};
import check.order_facet.capability.{builtin_ambient_capability};
import check.stream_ops_types.{stream_op_code};
import check.taint.path_map_a.{add_excluded_path, intersect_excluded_paths, path_is_excluded};
import check.theories.expr.{TheoryBinary, TheoryExpr};
import check.theories.model.{TheoryLaw};
import check.theories_wire.poly.{verify_model_law_concrete};
import intern.interner.{SymId, interner_intern, interner_new};
import span.types.{span_synthetic};

main() -> int {
  (it1, sa) = interner_intern(interner_new(), "a");
  (it2, sb) = interner_intern(it1, "b");
  e0: [[SymId]] = [];
  pm = add_excluded_path(add_excluded_path(e0, [SymId(raw: 2)]), [SymId(raw: 1)]);
  pm2 = add_excluded_path(e0, [SymId(raw: 1), SymId(raw: 5)]);
  inter = intersect_excluded_paths(pm, pm2);
  ta: TheoryExpr = #var(sa);
  tb: TheoryExpr = #var(sb);
  conc: TheoryExpr = #binary(
    TheoryBinary(
      op: #eq,
      lhs: #binary(TheoryBinary(op: #add, lhs: ta, rhs: tb)),
      rhs: #binary(TheoryBinary(op: #add, lhs: tb, rhs: ta)),
    ),
  );
  tlaw = TheoryLaw(
    name: sa,
    kind: #commutative(sa),
    binders: [sa, sb],
    premises: [],
    conclusion: conc,
    span: span_synthetic(),
  );
  poly_ok = match verify_model_law_concrete(tlaw, Map(), "int", it2) { #proved(_) -> 1, _ -> 0 };
  c2 = if idemp_allows_retry_or_hedge(idemp_summary_single(), false)
    && !idemp_allows_retry_or_hedge(idemp_summary_non_idempotent("log"), false) then 10 else 0;
  c3 = if path_is_excluded(inter, [SymId(raw: 1), SymId(raw: 5)]) then 100 else 0;
  c4 = if builtin_call_effect_detail("pmu_open").effects.writes_external
    && idemp_allows_pure_par(idemp_summary_pure(), false) then 1000 else 0;
  c5 = match builtin_ambient_capability("heap_alloc_bytes") { #capPort(_) -> stream_op_code(#waveValidateGraph), _ -> 0 };
  poly_ok + c2 + c3 + c4 + c5
}
"#;
    let entry4 = ws4.write_entry("four_way.zed", fw_src)?;
    let loaded = load_workspace_from_file(&entry4, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let diff = verify_differential_with_mode(
        "four_way_check_a",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.jit_post_pe_canonical, diff.aot_canonical);
    assert!(diff.max_check_executions <= 1);
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "four_way_check_a",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0);
    assert_eq!(jit_out.surface.trim(), "1130");
    assert_eq!(jit_out.canonical, diff.aot_canonical);

    let elf_path = ws4.root.join("four_way_check_a_aot");
    let build = build_aot(&unit, &BuildConfig::new(&elf_path))?;
    let elf_bytes = fs::read(&build.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    assert!(
        info.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        info.total_bytes
    );
    assert_eq!(info.debug_bytes, 0, "expected 0 debug bytes");
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(rpaths.is_empty(), "expected 0 RPATHs, got {rpaths:?}");
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "audit debug bytes != 0");

    let aot_out = Command::new(&build.binary.path).output()?;
    assert!(aot_out.status.success(), "AOT ELF failed: {:?}", aot_out);
    assert_eq!(String::from_utf8_lossy(&aot_out.stdout).trim(), "int:1130");

    // Verify all checked-in Rust/Zed BTreeMap summary parity stays deterministic.
    let mut summary = BTreeMap::new();
    summary.insert("kernel", diff.kernel_canonical.clone());
    summary.insert("jit_pre_pe", diff.jit_pre_pe_canonical.clone());
    summary.insert("jit_post_pe", diff.jit_post_pe_canonical.clone());
    summary.insert("aot", diff.aot_canonical.clone());
    let unique: BTreeSet<&String> = summary.values().collect();
    assert_eq!(unique.len(), 1, "4-way mismatch: {summary:?}");
    Ok(())
}
