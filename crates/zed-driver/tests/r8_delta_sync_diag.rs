#![forbid(unsafe_code)]
//! Mechanical delta-sync differential parity & 4-way AOT ELF test suite for
//! `zed/selfhost/diag/` <-> `crates/zed-diag/src/` (383-rule `O(1)` catalog,
//! `RuleIndex`, `repair_hint()`, RFC 8259 JSON, and Phase-C inverted-span clamping).

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::{
    DiagDoc, RepairSafety, RuleExplain, RuleIndex, Severity, all_rules, lookup_rule,
    render_all_rules_json, render_ansi, render_json, render_plain,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_syntax::ast_eq::ast_structurally_equal;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_delta_diag_{label}_{}_{id}", std::process::id());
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

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn no_prelude_cfg() -> CompileConfig {
    CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    }
}

fn walk_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            walk_zed_files(&path, out)?;
        } else {
            out.push(path);
        }
    }
    out.sort();
    Ok(())
}

fn stage_diag_ws(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
        options = \"bootstrap, deterministic\";\n";
    fs::write(tmp.0.join("zed.manifest"), manifest)?;
    let selfhost_root = Path::new(ROOT).join("zed/selfhost");
    let mut files = Vec::new();
    walk_zed_files(&selfhost_root.join("diag"), &mut files)?;
    walk_zed_files(&selfhost_root.join("span"), &mut files)?;
    for f in files {
        let rel = f.strip_prefix(&selfhost_root)?;
        let dst = tmp.0.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::copy(&f, dst)?;
    }
    Ok(tmp)
}

struct CompiledProbe {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledProbe {
    fn build(ws_root: &Path, entry_rel: &str, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let entry = ws_root.join(entry_rel);
        fs::write(&entry, entry_src)?;
        let ws = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
        let diag = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        assert!(!ws.has_errors(), "workspace load error:\n{diag}");
        let linked = link_workspace_to_source(&ws);
        let unit = compile_source_with_mode(entry_rel, &linked, no_prelude_cfg(), DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        assert_eq!(
            unit.diagnostics.warning_count(),
            0,
            "unexpected probe warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn call_owned(
        &self,
        fn_name: &str,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }

    fn call_str(&self, fn_name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let mut owned = Vec::with_capacity(args.len());
        for a in args {
            owned.push(ctx.heap.alloc_rope_str_owned(a)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.call_owned(fn_name, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after `{fn_name}`");
        match &val {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` returned {other:?}").into()),
        }
    }
}

fn first_diff_line(a: &str, b: &str) -> String {
    for (idx, (la, lb)) in a.lines().zip(b.lines()).enumerate() {
        if la != lb {
            return format!("line {}:\n  got:  {la:?}\n  want: {lb:?}", idx + 1);
        }
    }
    format!(
        "line count differs: got {} vs want {}",
        a.lines().count(),
        b.lines().count()
    )
}

#[test]
fn test_01_hygiene_canon_fmt_and_zero_warnings_on_all_diag_modules() -> TestRes {
    let root = Path::new(ROOT);
    let mut files = Vec::new();
    walk_zed_files(&root.join("zed/selfhost/diag"), &mut files)?;
    // 22 prior modules + 6 compact catalog shards (part4..9) + diag_catalog_{index,decode}.zed = 30.
    assert!(
        files.len() >= 30,
        "expected >= 30 .zed modules in zed/selfhost/diag, found {}",
        files.len()
    );

    let mut drift = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(root)?.display().to_string();
        assert_eq!(
            path.extension().and_then(|s| s.to_str()),
            Some("zed"),
            "{rel} must be a .zed file"
        );
        let src = fs::read_to_string(path)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        assert!(
            src.starts_with("//!") && src.contains("///"),
            "{rel} missing ZedDoc comments"
        );
        let mut run = 0usize;
        for (i, line) in src.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
            run = (run + 1) * usize::from(line.starts_with([' ', '\t', '}', ')', ']']));
            assert!(run < 80, "{rel}:{} function exceeds 80 LOC", i + 1);
        }
        for (i, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{} exceeds 110 cols ({})",
                i + 1,
                line.chars().count()
            );
            let has_host = line.contains(concat!("/ho", "me/"));
            assert!(!has_host, "{rel}:{} contains host path", i + 1);
            let nested = line.starts_with([' ', '\t']);
            assert!(
                !(nested && line.trim_start().starts_with("local ")),
                "{rel}:{} contains retired block-level `local`",
                i + 1
            );
        }
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
        if f1.changed || f1.formatted != src {
            drift.push(format!("{rel} ({})", first_diff_line(&src, &f1.formatted)));
        }
        let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, DotAssign)?;
        assert_eq!(
            f1.formatted, f2.formatted,
            "{rel} CanonFmt is not idempotent"
        );
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &f1.formatted, &mut i2, DotAssign);
        assert!(
            p2.errors.is_empty(),
            "{rel} reparse errors: {:?}",
            p2.errors
        );
        assert!(
            ast_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p2.arena, &i2, &p2.top_decls),
            "{rel} CanonFmt changed AST"
        );
    }
    assert!(
        drift.is_empty(),
        "CanonFmt DotAssign drift detected:\n{}",
        drift.join("\n")
    );

    // Type-check the entire `zed/selfhost/diag/lib.zed` graph under DotAssign with 0 warnings.
    let ws = stage_diag_ws("check_lib")?;
    let entry = ws.0.join("diag/lib.zed");
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "diag/lib.zed load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let unit = compile_source_with_mode("diag/lib.zed", &linked, no_prelude_cfg(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "diag/lib.zed check errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(
        unit.diagnostics.warning_count(),
        0,
        "diag/lib.zed warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

const CATALOG_PROBE_ZED: &str = r##"
//! Differential parity probe for the 383-rule `O(1)` diagnostic catalog, `RuleIndex`,
//! `repair_hint()`, RFC-8259 JSON escaping, and Phase-C inverted-span clamping.

import diag.diag_catalog.{
  RuleCatalog,
  all_rules,
  lookup_rule,
  render_all_rules_json,
  rule_catalog_lookup,
  rule_catalog_lookup_idx,
  rule_catalog_new,
};

import diag.diag_catalog_index.{
  RuleIndex,
  rule_index_from_codes,
  rule_index_get,
  rule_index_is_empty,
  rule_index_len,
};

import diag.diag_catalog_types.{
  rule_explain_new,
  rule_explain_render_json,
  rule_explain_render_plain,
  rule_explain_repair_hint,
};

import diag.model.{DiagDoc, diag_error, diag_with_primary_label, diag_with_secondary_label};

import diag.render_json.{render_json};

import diag.render_text.{render_ansi, render_plain};

import diag.text_util.{diag_int_dec};

import span.source.{SourceMap, source_map_new};

import span.types.{BytePos, FileId, Span, file_id_synthetic};

p_build_catalog() -> RuleCatalog = rule_catalog_new();

p_cat_count(cat: RuleCatalog) -> int = cat.rules.len;

p_cat_index_meta(cat: RuleCatalog) -> Utf8String = diag_int_dec(rule_index_len(cat.index))
  ++ "|"
  ++ (if rule_index_is_empty(cat.index) then "1" else "0");

p_cat_lookup_idx(cat: RuleCatalog, code: Utf8String) -> Utf8String =
  match rule_catalog_lookup_idx(cat, code) { #notFound -> "#notFound", i -> diag_int_dec(i) };

p_cat_lookup_plain(cat: RuleCatalog, code: Utf8String) -> Utf8String =
  match rule_catalog_lookup(cat, code) {
    #notFound -> "#notFound",
    r -> rule_explain_render_plain(r),
  };

p_cat_lookup_json(cat: RuleCatalog, code: Utf8String) -> Utf8String =
  match rule_catalog_lookup(cat, code) {
    #notFound -> "#notFound",
    r -> rule_explain_render_json(r),
  };

p_cat_lookup_hint(cat: RuleCatalog, code: Utf8String) -> Utf8String =
  match rule_catalog_lookup(cat, code) {
    #notFound -> "#notFound",
    r -> rule_explain_repair_hint(r),
  };

p_stateless_lookup(code: Utf8String) -> Utf8String = match lookup_rule(code) {
  #none -> "#none",
  r -> r.code ++ "|" ++ rule_explain_repair_hint(r),
};

p_all_json() -> Utf8String = render_all_rules_json();

p_all_codes_sorted() -> Utf8String {
  rs = all_rules();
  loop i {
    initial .out = "";
    while i < rs.len;
    sep = if i > 0 then "," else "";
    c = match rs[i] { #outOfBounds -> "", r -> r.code };
    out' = out ++ sep ++ c;
  }.out
}

p_custom_index_cases(case_id: Utf8String, q: Utf8String) -> Utf8String {
  codes: [Utf8String] = if case_id == "empty" {
    []
  } else if case_id == "single" {
    ["E_ONLY_ONE"]
  } else if case_id == "mixed" {
    ["e_Alpha", "W_Beta_1", "R_Gamma"]
  } else if case_id == "dup" {
    ["E_DUP", "E_OTHER", "e_dup"]
  } else {
    loop i {
      initial .out: [Utf8String] = [];
      while i < 256;
      out' = out.push("E_SYNTH_" ++ diag_int_dec(i));
    }.out
  };
  idx = rule_index_from_codes(codes);
  hit = match rule_index_get(idx, q) { #notFound -> "#notFound", v -> diag_int_dec(v) };
  diag_int_dec(rule_index_len(idx))
    ++ "|"
    ++ (if rule_index_is_empty(idx) then "1" else "0")
    ++ "|"
    ++ hit
}

p_json_escape_edge() -> Utf8String {
  r = rule_explain_new(
    "E_JSON_EDGE",
    "Quote \" & Slash \\ & Section \u{00a7} & Deg \u{00b0}",
    #remark,
    "Line1\nLine2\r\t\u{0008}\u{000c}\u{0000}\u{001b}🔥",
    "design/04-type-system-and-verification/07-diagnostics-and-repairs.md \u{00a7}7",
    "bad \"quote\" \\ path",
    "good \"hint\" \\ \u{00b0}C",
    #proofWaiver,
  );
  rule_explain_render_json(r) ++ "\n---\n" ++ rule_explain_render_plain(r)
}

local add_raw(m: SourceMap, name: Utf8String, src: Utf8String) -> { map: SourceMap, id: FileId } =
  match m.add_file_raw(name, src) {
    #fileTooLarge(_, _) -> { .map = m; .id = file_id_synthetic(); },
    #tooManyFiles -> { .map = m; .id = file_id_synthetic(); },
    (mm, fid) -> { .map = mm; .id = fid; },
  };

p_inverted_span(mode: Utf8String) -> Utf8String {
  a0 = add_raw(source_map_new(), "inv.zed", "alpha\nbeta\ngamma\n");
  f0 = a0.id;
  sp_multi = Span(file: f0, start: BytePos(raw: 11), end: BytePos(raw: 2));
  sp_single = Span(file: f0, start: BytePos(raw: 4), end: BytePos(raw: 1));
  sp_eof = Span(file: f0, start: BytePos(raw: 999), end: BytePos(raw: 0));
  doc_multi = diag_with_primary_label(diag_error("E_INV", sp_multi, "inverted span"), sp_multi, "kept label");
  doc_combo = diag_with_secondary_label(
    diag_with_secondary_label(doc_multi, sp_single, "single-line inverted"),
    sp_eof,
    "eof inverted",
  );
  if mode == "plain" {
    render_plain(doc_multi, a0.map)
  } else if mode == "ansi" {
    render_ansi(doc_multi, a0.map)
  } else if mode == "json" {
    render_json(doc_multi, a0.map)
  } else if mode == "combo_plain" {
    render_plain(doc_combo, a0.map)
  } else {
    render_json(doc_combo, a0.map)
  }
}

main() -> int = 0;
"##;

fn to_mixed_case(code: &str) -> String {
    code.chars()
        .enumerate()
        .map(|(i, c)| {
            if i % 2 == 0 {
                c.to_ascii_lowercase()
            } else {
                c.to_ascii_uppercase()
            }
        })
        .collect()
}

#[test]
fn test_02_all_383_rules_catalog_parity_case_insensitive_repair_hint_and_json() -> TestRes {
    let ws = stage_diag_ws("cat_parity")?;
    let probe = CompiledProbe::build(&ws.0, "probe_cat.zed", CATALOG_PROBE_ZED)?;

    let rust_rules = all_rules();
    assert_eq!(rust_rules.len(), 383, "expected 383 Rust catalog rules");

    // Verify strict ASCII ordering and uniqueness across Rust & Zed.
    let mut seen = BTreeSet::new();
    for r in rust_rules {
        assert!(seen.insert(r.code), "duplicate Rust rule {}", r.code);
    }
    let zed_codes = probe.call_str("p_all_codes_sorted", &[])?;
    let rust_codes = rust_rules
        .iter()
        .map(|r| r.code)
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(zed_codes, rust_codes, "383-rule sorted code order mismatch");

    // Verify exact byte-for-byte JSON parity for the entire 383-rule array (with repair_hint).
    let zed_all_json = probe.call_str("p_all_json", &[])?;
    let rust_all_json = render_all_rules_json();
    assert_eq!(
        zed_all_json, rust_all_json,
        "render_all_rules_json mismatch"
    );

    // Build pre-indexed RuleCatalog once in RtContext and verify ALL 383 rules in O(1)!
    let mut ctx = RtContext::default();
    let cat = probe.call_owned("p_build_catalog", &mut ctx, &[])?;

    let count_w = probe.call_owned("p_cat_count", &mut ctx, &[&cat])?;
    let count_val = count_w.as_int().ok_or("non-int p_cat_count")?;
    assert_eq!(count_val, 383);
    ctx.heap.release(count_w).map_err(|e| format!("{e:?}"))?;

    let meta_w = probe.call_owned("p_cat_index_meta", &mut ctx, &[&cat])?;
    let meta_v = word_to_kernel(&ctx, meta_w.as_ref(&ctx.heap)?)?;
    assert_eq!(meta_v, Value::Str("383|0".to_owned()));
    ctx.heap.release(meta_w).map_err(|e| format!("{e:?}"))?;

    let call_with_cat =
        |ctx: &mut RtContext, fn_name: &str, q: &str| -> Result<String, Box<dyn Error>> {
            let qw = ctx.heap.alloc_rope_str_owned(q)?;
            let out = probe.call_owned(fn_name, ctx, &[&cat, &qw])?;
            let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
            ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
            ctx.heap.release(qw).map_err(|e| format!("{e:?}"))?;
            match &val {
                Value::Str(s) => Ok(s.clone()),
                other => Err(format!("`{fn_name}` returned {other:?}").into()),
            }
        };

    for (expected_idx, rule) in rust_rules.iter().enumerate() {
        let idx_str = expected_idx.to_string();
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_idx", rule.code)?,
            idx_str,
            "exact index mismatch for {}",
            rule.code
        );
        let lower = rule.code.to_ascii_lowercase();
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_idx", &lower)?,
            idx_str,
            "lowercase index mismatch for {}",
            rule.code
        );
        let trimmed_mixed = format!(" \t{}\u{00A0}\u{3000}\n", to_mixed_case(rule.code));
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_idx", &trimmed_mixed)?,
            idx_str,
            "unicode-trimmed mixed-case index mismatch for {}",
            rule.code
        );
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_plain", rule.code)?,
            rule.render_plain(),
            "render_plain mismatch for {}",
            rule.code
        );
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_json", &lower)?,
            rule.render_json(),
            "render_json mismatch for {}",
            rule.code
        );
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_hint", &trimmed_mixed)?,
            rule.repair_hint(),
            "repair_hint mismatch for {}",
            rule.code
        );
        assert_eq!(lookup_rule(rule.code), Some(rule));
        assert_eq!(lookup_rule(&lower), Some(rule));
        assert_eq!(lookup_rule(&trimmed_mixed), Some(rule));
    }

    // Fail-closed `#notFound` on unknown, empty, whitespace-only, and partial-prefix codes.
    let misses = [
        "E_NONEXISTENT_SENTINEL",
        "e_nonexistent_sentinel",
        "  E_NONEXISTENT_SENTINEL  ",
        "",
        "   \t\r\n  ",
        "\u{00A0}\u{3000}",
        "E_TYPE",
        "E_TYPE_MISMATCH_EXTRA",
        "R_OPT_UNKNOWN",
        "W_UNKNOWN_SENTINEL",
    ];
    for miss in misses {
        assert_eq!(lookup_rule(miss), None, "Rust expected None for {miss:?}");
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_idx", miss)?,
            "#notFound",
            "Zed lookup_idx must fail closed on {miss:?}"
        );
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_plain", miss)?,
            "#notFound",
            "Zed lookup_plain must fail closed on {miss:?}"
        );
        assert_eq!(
            call_with_cat(&mut ctx, "p_cat_lookup_hint", miss)?,
            "#notFound",
            "Zed lookup_hint must fail closed on {miss:?}"
        );
    }

    ctx.heap.release(cat).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after catalog loop");

    // Stateless `lookup_rule` parity on representatives spanning parts 1..9 (Error, Warning, Remark, miss).
    let stateless_samples = [
        "E_AMBIGUOUS_CALL",
        "E_AD_ARITY_MISMATCH",
        "E_COST_REASON_REQUIRED",
        "E_GEN_NON_INJECTIVE_MUT_KEY",
        "E_QUANT_STOCHASTIC_SEED_REQUIRED",
        "E_REPLAY_CHAIN_TAMPERED",
        "R_OPT_TAILCALL",
        "W_DEPRECATED",
        "E_USER_GRAMMAR_INVALID",
        "E_NONEXISTENT_SENTINEL",
    ];
    for sample in stateless_samples {
        let want = match lookup_rule(sample) {
            Some(r) => format!("{}|{}", r.code, r.repair_hint()),
            None => "#none".to_owned(),
        };
        assert_eq!(probe.call_str("p_stateless_lookup", &[sample])?, want);
    }

    // Custom `RuleIndex` parity against Rust `RuleIndex::from_codes` across corner cases.
    let custom_sets: [(&str, Vec<String>, Vec<&str>); 5] = [
        ("empty", vec![], vec!["E_TYPE_MISMATCH", ""]),
        (
            "single",
            vec!["E_ONLY_ONE".to_owned()],
            vec!["E_ONLY_ONE", " e_only_one ", "E_OTHER", ""],
        ),
        (
            "mixed",
            vec![
                "e_Alpha".to_owned(),
                "W_Beta_1".to_owned(),
                "R_Gamma".to_owned(),
            ],
            vec!["E_ALPHA", "w_beta_1", "  r_gamma  ", "E_DELTA"],
        ),
        (
            "dup",
            vec!["E_DUP".to_owned(), "E_OTHER".to_owned(), "e_dup".to_owned()],
            vec!["E_DUP", "e_dup", "E_OTHER", "E_MISSING"],
        ),
        (
            "synth",
            (0..256).map(|i| format!("E_SYNTH_{i}")).collect(),
            vec!["E_SYNTH_0", "e_synth_127", "  E_SYNTH_255  ", "E_SYNTH_256"],
        ),
    ];
    for (case_id, codes, queries) in custom_sets {
        let ridx = RuleIndex::from_codes(codes);
        for q in queries {
            let hit = match ridx.get(q) {
                Some(i) => i.to_string(),
                None => "#notFound".to_owned(),
            };
            let want = format!("{}|{}|{hit}", ridx.len(), u8::from(ridx.is_empty()));
            assert_eq!(
                probe.call_str("p_custom_index_cases", &[case_id, q])?,
                want,
                "custom RuleIndex mismatch for case={case_id} q={q:?}"
            );
        }
    }

    // JSON escaping & plain rendering parity on quotes, backslashes, controls, non-ASCII, emoji.
    let edge_rule = RuleExplain {
        code: "E_JSON_EDGE",
        title: "Quote \" & Slash \\ & Section \u{00a7} & Deg \u{00b0}",
        severity: Severity::Remark,
        summary: "Line1\nLine2\r\t\u{0008}\u{000c}\u{0000}\u{001b}🔥",
        spec_ref: "design/04-type-system-and-verification/07-diagnostics-and-repairs.md \u{00a7}7",
        bad_example: "bad \"quote\" \\ path",
        good_example: "good \"hint\" \\ \u{00b0}C",
        typical_safety: RepairSafety::ProofWaiver,
    };
    let want_edge = format!(
        "{}\n---\n{}",
        edge_rule.render_json(),
        edge_rule.render_plain()
    );
    assert_eq!(
        probe.call_str("p_json_escape_edge", &[])?,
        want_edge,
        "JSON escaping / plain rendering edge-case parity mismatch"
    );

    Ok(())
}

#[test]
fn test_03_phase_c_inverted_span_clamping_parity() -> TestRes {
    let ws = stage_diag_ws("inv_span")?;
    let probe = CompiledProbe::build(&ws.0, "probe_inv.zed", CATALOG_PROBE_ZED)?;

    let mut sm = SourceMap::new();
    let f0 = sm.add_file_raw("inv.zed", "alpha\nbeta\ngamma\n")?;
    let sp_multi = Span {
        file: f0,
        start: BytePos(11),
        end: BytePos(2),
    };
    let sp_single = Span {
        file: f0,
        start: BytePos(4),
        end: BytePos(1),
    };
    let sp_eof = Span {
        file: f0,
        start: BytePos(999),
        end: BytePos(0),
    };
    let doc_multi = DiagDoc::error("E_INV", sp_multi, "inverted span")
        .with_primary_label(sp_multi, "kept label");
    let doc_combo = doc_multi
        .clone()
        .with_secondary_label(sp_single, "single-line inverted")
        .with_secondary_label(sp_eof, "eof inverted");

    let plain = render_plain(&doc_multi, &sm);
    assert!(
        plain.contains(" 3 | gamma\n"),
        "missing start line:\n{plain}"
    );
    assert!(plain.contains("^ kept label"), "missing label:\n{plain}");

    let cases = [
        ("plain", plain),
        ("ansi", render_ansi(&doc_multi, &sm)),
        ("json", render_json(&doc_multi, &sm)),
        ("combo_plain", render_plain(&doc_combo, &sm)),
        ("combo_json", render_json(&doc_combo, &sm)),
    ];
    for (mode, want) in cases {
        let got = probe.call_str("p_inverted_span", &[mode])?;
        assert_eq!(got, want, "inverted-span parity mismatch for mode={mode}");
    }
    Ok(())
}

fn assert_4way_elf_under_1mb(
    tag: &str,
    ws_root: &Path,
    entry_src: &str,
    expected: &str,
) -> TestRes {
    let entry = ws_root.join(format!("{tag}.zed"));
    fs::write(&entry, entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] workspace load failed:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] 4-way differential failed: {e:?}"))?;

    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    eprintln!(
        "[r8_delta_sync_diag] {tag}: 4-way PASS ({expected}), stripped AOT ELF = {} B (< {MAX_STANDALONE_AOT_BYTES})",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(tag, &linked, no_prelude_cfg(), DotAssign)?;
    assert!(!unit.has_errors());
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked heap objects");

    let out_dir = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(out_dir.0.join(tag)))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "[{tag}] AOT ELF contains debug bytes");
    assert!(
        extract_elf_rpaths(&elf)?.is_empty(),
        "[{tag}] AOT ELF contains RPATH"
    );
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        let hit = COMPILER_SYMBOL_DENYLIST
            .iter()
            .any(|banned| low.contains(&banned.to_ascii_lowercase()));
        assert!(!hit, "[{tag}] AOT ELF contains compiler symbol `{sym}`");
    }
    Ok(())
}

#[test]
fn test_04_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let ws = stage_diag_ws("four_way")?;
    let catalog_4way_src = r#"
//! 4-way differential parity harness for the 383-rule `O(1)` catalog & `RuleIndex`.

import diag.diag_catalog.{
  rule_catalog_lookup,
  rule_catalog_lookup_idx,
  rule_catalog_new,
};

import diag.diag_catalog_index.{rule_index_from_codes, rule_index_get, rule_index_len};

import diag.diag_catalog_types.{rule_explain_render_json, rule_explain_repair_hint};

main() -> int {
  cat = rule_catalog_new();
  idx_ok = match rule_catalog_lookup_idx(cat, "  r_opt_tailcall ") { #notFound -> false, i -> i >= 0 };
  hit_ok = match rule_catalog_lookup(cat, "e_user_grammar_invalid") {
    #notFound -> false,
    r -> rule_explain_repair_hint(r) == r.good_example && rule_explain_render_json(r).byte_len > 40,
  };
  miss_ok = match rule_catalog_lookup(cat, "E_NONEXISTENT_SENTINEL") { #notFound -> true, _ -> false };
  ridx = rule_index_from_codes(["E_A", "W_B", "R_C"]);
  ridx_ok = rule_index_len(ridx) == 3
    && (match rule_index_get(ridx, " w_b ") { #notFound -> false, v -> v == 1 })
    && (match rule_index_get(ridx, "E_NONEXISTENT_SENTINEL") { #notFound -> true, _ -> false });
  if cat.rules.len == 383 && idx_ok && hit_ok && miss_ok && ridx_ok then 42 else 0
}
"#;
    assert_4way_elf_under_1mb("delta_sync_catalog_4way", &ws.0, catalog_4way_src, "int:42")?;

    let render_4way_src = r#"
//! 4-way differential parity harness for Phase-C inverted-span clamping text rendering.

import diag.model.{diag_error, diag_with_primary_label};

import diag.render_text.{render_plain};

import span.source.{source_map_new};

import span.types.{BytePos, Span, file_id_synthetic};

main() -> int {
  (sm, f0) = match source_map_new().add_file_raw("inv.zed", "alpha\nbeta\ngamma\n") {
    #fileTooLarge(_, _) -> (source_map_new(), file_id_synthetic()),
    #tooManyFiles -> (source_map_new(), file_id_synthetic()),
    pair -> pair,
  };
  inv = Span(file: f0, start: BytePos(raw: 11), end: BytePos(raw: 2));
  doc = diag_with_primary_label(diag_error("E_INV", inv, "inv"), inv, "kept");
  p = render_plain(doc, sm);
  if p.byte_len > 20 then 43 else 0
}
"#;
    assert_4way_elf_under_1mb("delta_sync_render_4way", &ws.0, render_4way_src, "int:43")?;

    let bag_4way_src = r#"
//! 4-way differential parity harness for `DiagBag` sort/dedup & RFC-8259 JSON rendering.

import diag.bag.{diag_bag_into_sorted, diag_bag_new, diag_bag_push};

import diag.model.{diag_error, diag_with_primary_label};

import diag.render_json.{render_json_batch};

import span.source.{source_map_new};

import span.types.{BytePos, Span, file_id_synthetic};

main() -> int {
  (sm, f0) = match source_map_new().add_file_raw("inv.zed", "alpha\nbeta\ngamma\n") {
    #fileTooLarge(_, _) -> (source_map_new(), file_id_synthetic()),
    #tooManyFiles -> (source_map_new(), file_id_synthetic()),
    pair -> pair,
  };
  inv = Span(file: f0, start: BytePos(raw: 11), end: BytePos(raw: 2));
  doc = diag_with_primary_label(diag_error("E_INV", inv, "inv"), inv, "kept");
  sorted = diag_bag_into_sorted(diag_bag_push(diag_bag_push(diag_bag_new(), doc), doc));
  j = render_json_batch(sorted, sm);
  if sorted.len == 1 && j.byte_len > 20 then 44 else 0
}
"#;
    assert_4way_elf_under_1mb("delta_sync_bag_4way", &ws.0, bag_4way_src, "int:44")?;
    Ok(())
}
