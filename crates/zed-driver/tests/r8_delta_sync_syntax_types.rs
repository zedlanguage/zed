#![forbid(unsafe_code)]
//! Mechanical delta-sync differential parity, hygiene, strict ZedDoc, and 4-way AOT ELF
//! test suite for `zed/selfhost/syntax/` <-> `crates/zed-syntax/src/` and
//! `zed/selfhost/types/` <-> `crates/zed-types/src/` (Wave 1B/2, Phase-C Audit Chunks 1-3,
//! `DotAssign`, `IntervalSet`, `@idempotentWrite`, `RemapClause`, and `Expr::Hole`/`Type::Hole`).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_driver::SyntaxMode::{DotAssign, Legacy};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId, StmtId, Type, TypeId};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, ParsedNode, ScalarValue, parse_user_grammar_spec,
};
use zed_syntax::{
    analyze_loop_syntax_ext, ast_structurally_equal, check_modules_structurally_equal_with_mode,
    format_module_with_mode, format_source_canonical_with_mode, parse_module_with_mode,
    reflow_comment_block,
};
use zed_types::coll_rules::{is_finite_iterable, is_valid_key_type_declared_fields};
use zed_types::int_set::int_diff_is_empty;
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, ZeroPointMode,
};
use zed_types::{
    CanonicalIntervalSet, ClosedInterval, FacetArg, FacetRegistry, FiniteLattice, KeyValidity,
    LookupOutcome, MissAtomKind, PRELUDE_FACET_COUNT, SubtypeChecker, TypeArena, classify_lookup,
    extract_i64_interval_set, format_type, interval_set_to_type, is_finite_collection,
    is_finite_type, is_provably_infinite_domain, is_valid_key_type, language_defined_facts,
    prelude_facet_defs, record_field_type, record_with_fields,
};

type TestRes = Result<(), Box<dyn Error>>;
const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const SELFHOST_PKGS: &[&str] = &[
    "span", "intern", "hash", "ds", "num", "domains", "syntax", "types",
];
const TY_PKGS: &[&str] = &["span", "intern", "hash", "ds", "num", "domains", "types"];
const SYN_PKGS: &[&str] = &["span", "intern", "hash", "ds", "syntax"];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_synty_{label}_{}_{id}", std::process::id()));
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

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    out.extend(discover_zed_files(dir)?);
    Ok(())
}

fn stage_pkgs(label: &str, pkgs: &[&str]) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let sh = Path::new(ROOT).join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), tmp.0.join("zed.manifest"))?;
    let mut files = Vec::new();
    for p in pkgs {
        walk_zed(&sh.join(p), &mut files)?;
    }
    for f in files {
        let dst = tmp.0.join(f.strip_prefix(&sh)?);
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p)?;
        }
        fs::copy(&f, dst)?;
    }
    Ok(tmp)
}

fn load_linked(entry: &Path) -> Result<String, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

struct CompiledProbe {
    interner: Interner,
    jit: JitModule,
}
impl CompiledProbe {
    fn build(
        ws_root: &Path,
        rel: &str,
        src: &str,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
        let entry = ws_root.join(rel);
        fs::write(&entry, src)?;
        let linked = load_linked(&entry)?;
        let mut it = Interner::new();
        let (p, r, t) = zed_check::check_module_source_with_config(
            FileId(0),
            &linked,
            &mut it,
            zed_check::CheckConfig::DOT_ASSIGN,
        );
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "[{rel}] {:?} {:?}",
            p.errors,
            r.errors
        );
        assert!(
            t.diags.error_count() == 0 && t.diags.warning_count() == 0,
            "[{rel}] {:?}",
            t.diags
        );
        let mut roots = Vec::with_capacity(entries.len());
        for &w in entries {
            let suf = format!("_pub_{w}");
            let id = r
                .defs
                .iter_enumerated()
                .find(|(_, d)| {
                    let s = it.resolve_or_empty(d.name);
                    d.is_top && (s == w || (s.starts_with("__zed_u") && s.ends_with(&suf)))
                })
                .map(|(id, _)| id)
                .ok_or_else(|| format!("missing `{w}`"))?;
            roots.push(id);
        }
        let rts = ElabReachRoots::Explicit(roots);
        let elab =
            elaborate_unit_checked_with_roots(&p.arena, &p.top_decls, &r, &t, &[], &rts, &it)?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &it)?;
        let atoms = zed_codegen::AtomTable::from_interner(&mut it);
        let jcfg = JitConfig {
            opt_level: OptLevel::Fast,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self { interner: it, jit })
    }

    fn call(&self, name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let mut owned = Vec::with_capacity(args.len());
        for a in args {
            owned.push(ctx.heap.alloc_rope_str_owned(a)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after `{name}`");
        let Value::Str(ref s) = val else {
            return Err(format!("`{name}` -> {val:?}").into());
        };
        Ok(s.clone())
    }
}

fn first_diff_line(a: &str, b: &str) -> String {
    a.lines()
        .zip(b.lines())
        .enumerate()
        .find(|(_, (la, lb))| la != lb)
        .map_or_else(
            || format!("lines {} vs {}", a.lines().count(), b.lines().count()),
            |(i, (la, lb))| format!("line {}: {la:?} != {lb:?}", i + 1),
        )
}

fn check_pkg_docs(
    root: &Path,
    pkg: &str,
    cfg: DocSiteConfig,
) -> Result<Vec<zed_driver::doc_site::DocModule>, Box<dyn Error>> {
    let mut pf = Vec::new();
    walk_zed(&root.join("zed/selfhost").join(pkg), &mut pf)?;
    let mut mods = Vec::with_capacity(pf.len());
    for path in pf {
        let rel = path.strip_prefix(root)?.display().to_string();
        let mp = rel
            .trim_start_matches("zed/selfhost/")
            .trim_end_matches(".zed")
            .replace('/', ".");
        let dm = extract_doc_module_source(pkg, &mp, &rel, &fs::read_to_string(&path)?, cfg)?;
        if pkg == "syntax" || pkg == "types" {
            for it in &dm.items {
                assert!(
                    !it.doc.summary_text.trim().is_empty(),
                    "undoc `{mp}::{}`",
                    it.qualified_name
                );
            }
        }
        mods.push(dm);
    }
    if pkg == "syntax" || pkg == "types" {
        let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods.clone()), DotAssign)?;
        let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        assert!(
            bad.is_empty(),
            "Standalone ZedDoc `{pkg}`:\n{}",
            bad.join("\n")
        );
    }
    Ok(mods)
}

#[test]
fn test_01_hygiene_canon_fmt_zero_warnings_and_strict_doc_links() -> TestRes {
    let root = Path::new(ROOT);
    let (mut syn_files, mut ty_files) = (Vec::new(), Vec::new());
    walk_zed(&root.join("zed/selfhost/syntax"), &mut syn_files)?;
    walk_zed(&root.join("zed/selfhost/types"), &mut ty_files)?;
    assert!(
        syn_files.len() >= 253 && ty_files.len() >= 161,
        "unexpected selfhost file count: syntax={}, types={}",
        syn_files.len(),
        ty_files.len()
    );
    let mut drift = Vec::new();
    for path in syn_files.iter().chain(&ty_files) {
        let rel = path.strip_prefix(root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        assert!(
            src.lines().count() <= 500 && src.starts_with("//!"),
            "{rel}"
        );
        if rel.starts_with("zed/selfhost/types/facet") {
            assert!(
                !src.contains("24 prelude")
                    && !src.contains("24 canonical prelude")
                    && !src.contains("34 language"),
                "{rel}: stale facet/lang-fact doc count"
            );
        }
        for (i, line) in src.lines().enumerate() {
            let ws = line.split_whitespace().collect::<Vec<_>>().join(" ");
            let code = line.split("//").next().unwrap_or("");
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", i + 1);
            assert!(!line.contains(concat!("/ho", "me/")), "{rel}:{}", i + 1);
            assert!(
                !(line.starts_with([' ', '\t']) && line.trim_start().starts_with("local ")),
                "{rel}:{} block local",
                i + 1
            );
            assert!(!ws.contains("else _ ->"), "{rel}:{} else _ ->", i + 1);
            assert!(
                !code.contains(" / ") || code.contains('"'),
                "{rel}:{} `/`",
                i + 1
            );
        }
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse: {:?}", p1.errors);
        for &id in &p1.top_decls {
            if matches!(
                p1.arena.decl(id),
                Some(Decl::Function { .. } | Decl::Method { .. })
            ) {
                let sp = p1.arena.decl_span(id).ok_or("span")?;
                assert!(
                    src[sp.start.as_usize()..sp.end.as_usize()].lines().count() <= 80,
                    "{rel}"
                );
            }
        }
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
        if f1.changed || f1.formatted != src {
            drift.push(format!("{rel} ({})", first_diff_line(&src, &f1.formatted)));
        }
        let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, DotAssign)?;
        assert_eq!(f1.formatted, f2.formatted, "{rel} not idempotent");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &f1.formatted, &mut i2, DotAssign);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            DotAssign,
        )
        .map_err(|m| format!("{rel} AST drift: {m:?}"))?;
    }
    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));
    let doc_cfg = DocSiteConfig {
        syntax_mode: DotAssign,
        document_private: true,
        strict_links: true,
    };
    let mut doc_mods = Vec::new();
    for pkg in SELFHOST_PKGS {
        doc_mods.extend(check_pkg_docs(root, pkg, doc_cfg)?);
    }
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(doc_mods), DotAssign)?;
    let bad: Vec<_> = rep
        .errors
        .iter()
        .filter(|e| e.module.starts_with("syntax.") || e.module.starts_with("types."))
        .map(format_doc_issue)
        .collect();
    assert!(bad.is_empty(), "ZedDoc issues:\n{}", bad.join("\n"));
    Ok(())
}

const SYNTAX_PROBE_SRC: &str = r##"//! Differential probe for synced `zed/selfhost/syntax/` deltas.
import ds.id.{int_to_str}; import intern.interner.{interner_new, interner_resolve_or_empty}; import span.types.{file_id_new};
import syntax.ast.{arena_decl, arena_decl_count, arena_expr, arena_expr_count, arena_stmt_count, arena_ty, arena_type_count};
import syntax.ast.dot_assign.{SyntaxMode}; import syntax.ast.dot_assign_arena.{arena_stmt_exposed_names};
import syntax.ast.gen_dot.{analyze_loop_syntax_ext}; import syntax.ast.spec_meta_arena.{arena_inherited_interface_fields, arena_interface_imported_field_bindings};
import syntax.ast_eq.{ast_structurally_equal, check_modules_structurally_equal_with_mode}; import syntax.format.{format_module_with_mode};
import syntax.format.canon.{format_source_canonical_with_mode}; import syntax.format.comment_reflow.{reflow_comment_block};
import syntax.format.trivia.{source_trivia_extract}; import syntax.lexer.{lex_recovering};
import syntax.lexer.nfc.{canonical_compose, sort_by_ccc}; import syntax.lexer.nfc_lookup.{nfc_tables_load};
import syntax.parser.{parse_module_with_mode}; import syntax.peg.types.{peg_int_dec}; import syntax.peg.verify_lr.{sort_strs};
local mode_of(tag: Utf8String) -> SyntaxMode = if tag == "dot" then #dotAssign else #legacy;
probe_parse_fmt_summary(mode_tag: Utf8String, src: Utf8String) -> Utf8String {
  mode = mode_of(mode_tag); (it, out) = parse_module_with_mode(file_id_new(0), src, interner_new(), mode);
  eh = loop i { initial .c = 0; while i < arena_expr_count(out.arena); c' = match arena_expr(out.arena, i) { #hole -> c + 1, _ -> c }; }.c;
  th = loop i { initial .c = 0; while i < arena_type_count(out.arena); c' = match arena_ty(out.arena, i) { #hole -> c + 1, _ -> c }; }.c;
  rm = loop i { initial .c = 0; while i < arena_expr_count(out.arena); c' = match arena_expr(out.arena, i) { #remap(_) -> c + 1, _ -> c }; }.c;
  sf = loop i { initial .c = 0; while i < arena_expr_count(out.arena); c' = match arena_expr(out.arena, i) { #safeField(_) -> c + 1, _ -> c }; }.c;
  pa = loop i { initial .c = 0; while i < arena_type_count(out.arena); c' = match arena_ty(out.arena, i) { #arrow(ar) -> if ar.partial then c + 1 else c, _ -> c }; }.c;
  f_std = format_module_with_mode(out.arena, it, out.top_decls, mode);
  f_can = match format_source_canonical_with_mode(file_id_new(0), src, mode) { #astMismatch(_) -> "<CANON_ERR>", #commentRelocated(_) -> "<CANON_ERR>", #parseFailed(_) -> "<CANON_ERR>", #reparseFailed(_) -> "<CANON_ERR>", c -> c.formatted };
  int_to_str(out.errors.len) ++ "|" ++ int_to_str(eh) ++ "|" ++ int_to_str(th) ++ "|" ++ int_to_str(rm) ++ "|" ++ int_to_str(sf) ++ "|" ++ int_to_str(pa) ++ "||" ++ f_std ++ "||" ++ f_can
}
probe_ast_eq(mode_tag: Utf8String, a_src: Utf8String, b_src: Utf8String) -> Utf8String {
  mode = mode_of(mode_tag); (ia, oa) = parse_module_with_mode(file_id_new(0), a_src, interner_new(), mode); (ib, ob) = parse_module_with_mode(file_id_new(1), b_src, interner_new(), mode);
  es = ast_structurally_equal(oa.arena, ia, oa.top_decls, ob.arena, ib, ob.top_decls);
  em = match check_modules_structurally_equal_with_mode(oa.arena, ia, oa.top_decls, ob.arena, ib, ob.top_decls, mode) { #ok -> true, #err(_) -> false };
  (if es then "1" else "0") ++ "|" ++ (if em then "1" else "0")
}
probe_iface_fields(src: Utf8String) -> Utf8String {
  (it, out) = parse_module_with_mode(file_id_new(0), src, interner_new(), #dotAssign);
  loop i {
    initial .acc = ""; while i < arena_decl_count(out.arena);
    acc' = match arena_decl(out.arena, i) {
      #interface(iface) -> {
        inh = arena_inherited_interface_fields(out.arena, iface.name); imp = arena_interface_imported_field_bindings(out.arena, iface.members);
        s1 = loop j { initial .s = ""; while j < inh.len; s' = match inh[j] else #outOfBounds -> #none { #none -> s, (fnm, _) -> s ++ (if s == "" then "" else ",") ++ interner_resolve_or_empty(it, fnm) }; }.s;
        s2 = loop j { initial .s = ""; while j < imp.len; s' = match imp[j] else #outOfBounds -> #none { #none -> s, (fnm, _, _) -> s ++ (if s == "" then "" else ",") ++ interner_resolve_or_empty(it, fnm) }; }.s;
        acc ++ interner_resolve_or_empty(it, iface.name) ++ ":" ++ s1 ++ "/" ++ s2 ++ ";"
      },
      _ -> acc,
    };
  }.acc
}
probe_phase_c_extras(src: Utf8String) -> Utf8String {
  (it, out) = parse_module_with_mode(file_id_new(0), src, interner_new(), #dotAssign);
  ec = loop i { initial .c = 0; while i < arena_stmt_count(out.arena); c' = c + arena_stmt_exposed_names(out.arena, i).len; }.c;
  oc = loop i { initial .c = 0; while i < arena_expr_count(out.arena); c' = match arena_expr(out.arena, i) { #loop(_) -> c + analyze_loop_syntax_ext(out.arena, it, i).outer_loop_updates.len, _ -> c }; }.c;
  int_to_str(out.errors.len) ++ "|" ++ int_to_str(ec) ++ "|" ++ int_to_str(oc)
}
probe_reflow(body: Utf8String) -> Utf8String {
  lines = reflow_comment_block("//", [body], 0, 40);
  loop i { initial .s = ""; while i < lines.len; s' = s ++ (if i > 0 then "\n" else "") ++ (lines[i] else #outOfBounds -> ""); }.s
}
probe_hardening_syntax() -> Utf8String {
  sc = sort_by_ccc([(230, 10), (0, 1), (230, 20), (1, 2), (230, 30)]);
  (_, c0) = sc[0] else #outOfBounds -> (0, 0); (_, c2) = sc[2] else #outOfBounds -> (0, 0); (_, c4) = sc[4] else #outOfBounds -> (0, 0);
  ccc_ok = c0 == 1 && c2 == 10 && c4 == 30;
  comp = canonical_compose(nfc_tables_load(), [101, 769, 97, 768, 101, 769]);
  cmp_ok = comp.len == 3 && (comp[0] else #outOfBounds -> 0) == 233 && (comp[1] else #outOfBounds -> 0) == 224 && (comp[2] else #outOfBounds -> 0) == 233;
  dec = peg_int_dec(0) ++ "," ++ peg_int_dec(-42) ++ "," ++ peg_int_dec(9876543210);
  ss = sort_strs(["delta", "alpha", "charlie", "alpha", "bravo"]);
  sss = loop i { initial .s = ""; while i < ss.len; s' = s ++ (if i > 0 then "," else "") ++ (ss[i] else #outOfBounds -> ""); }.s;
  tsrc = "// c1\n\n// c2\n\n// c3\n\nf() -> int = 1;\n";
  (_it, lx) = lex_recovering(file_id_new(0), tsrc, interner_new());
  tr = source_trivia_extract(tsrc, lx.tokens);
  bl = loop i { initial .c = 0; while i < tr.comments.len; c' = c + (match tr.comments[i] else #outOfBounds -> #none { #none -> 0, cm -> if cm.blank_line_after then 1 else 0 }); }.c;
  (if ccc_ok && cmp_ok then "1" else "0") ++ "|" ++ dec ++ "|" ++ sss ++ "|" ++ int_to_str(tr.comments.len) ++ "|" ++ int_to_str(bl)
}
main() -> int = 0;"##;

const UG_PROBE_SRC: &str = r##"//! Differential probe for `user_grammar` Phase-C f32 single-rounding.
import ds.id.{int_to_str};
import syntax.tests.user_grammar_probe_fmt.{ug_compile_spec_ok};
import syntax.user_grammar.engine_recover.{compiled_ug_parse_text};
import syntax.user_grammar.value.{doc_field_by_name, doc_node};
probe_ug_f32_bits(spec_src: Utf8String, rule: Utf8String, input: Utf8String) -> Utf8String = match ug_compile_spec_ok(spec_src) {
  #err(_) -> "COMPILE_ERR",
  #ok(g) -> match compiled_ug_parse_text(g, rule, input) { #err(_) -> "PARSE_ERR", #ok(doc) -> match doc_field_by_name(doc, doc.root, "v") { #none -> "NO_FIELD", vid -> match doc_node(doc, vid) { #scalar(#f32Bits(b)) -> int_to_str(b), _ -> "NOT_F32" } } },
};
main() -> int = 0;"##;

fn rust_parse_fmt_summary(mode: SyntaxMode, src: &str) -> String {
    let mut it = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut it, mode);
    let (mut eh, mut th, mut rm, mut sf, mut pa) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for raw in 0..out.arena.expr_count() {
        match out.arena.expr(ExprId(raw as u32)) {
            Some(Expr::Hole) => eh += 1,
            Some(Expr::Remap(_)) => rm += 1,
            Some(Expr::SafeField { .. }) => sf += 1,
            _ => {}
        }
    }
    for raw in 0..out.arena.type_count() {
        match out.arena.ty(TypeId(raw as u32)) {
            Some(Type::Hole) => th += 1,
            Some(Type::Arrow { partial: true, .. }) => pa += 1,
            _ => {}
        }
    }
    let f_std = format_module_with_mode(&out.arena, &it, &out.top_decls, mode);
    let f_can = format_source_canonical_with_mode(FileId(0), src, mode)
        .map_or_else(|_| "<CANON_ERR>".to_owned(), |c| c.formatted);
    format!(
        "{}|{eh}|{th}|{rm}|{sf}|{pa}||{f_std}||{f_can}",
        out.errors.len()
    )
}

#[test]
fn test_02_differential_syntax_holes_remap_dot_assign_and_phase_c() -> TestRes {
    let ws = stage_pkgs("syntax_diff", SYN_PKGS)?;
    let probe = CompiledProbe::build(
        &ws.0,
        "syntax_probe.zed",
        SYNTAX_PROBE_SRC,
        &[
            "probe_parse_fmt_summary",
            "probe_ast_eq",
            "probe_iface_fields",
            "probe_phase_c_extras",
            "probe_reflow",
            "probe_hardening_syntax",
        ],
    )?;

    let dot_cases: &[&str] = &[
        "f(x: ?) -> ? {\n  y = ?;\n  x + y\n}\n",
        "f(x: int ->? int, r: { a: int }) -> int | #none {\n  _ = ?;\n  r?.a\n}\n",
        "struct Opt grammar { a: digit? }\nstruct Bin grammar { hdr: bytes(0x5A, 0x45) len: u8 }\n",
        "type H = ? | int;\ncheck_h(x: int) -> bool = x is ?;\n",
        "f(m: [int]) = m as k -> v into k -> v + 1;\ng(m: [int]) = m as (a, b) -> v into (b, a) -> v >< (+);\nh(m: [int]) = m as k -> v into (row: k, col: v) -> total: v >< +;\np(m: [int]) = m as (k -> v) into (k -> v).orderedValues;\n",
        "f(m: [int]) {\n  m as k -> v into k -> v\n}\n",
        "needs_esc(cp: int) -> bool = cp is int[0..<32, 92, 127, 128..=159];\ndeep(x: int) = x.a.b[0]?.c::len;\n",
        "// keep comment before hole\nf() -> ? = ?; // trailing comment\n",
        "bad_else(a: int, b: int) -> int = a div b else 0;\n",
        "bad_mix(c: bool) -> int = if c then 1 else { 2 };\n",
        "bad_no_else(c: bool) -> int = if c then 1;\n",
        "bad_local() -> int { local local x = 1; x }\n",
        "bad_dots() -> int { y = ...x; y }\n",
        "bad_wild() -> int { ._ = 1; 0 }\n",
        "bad_primed(r: { x: int }) -> int = loop { initial x = 0; .{ x' } = r; x };\n",
    ];
    for &src in dot_cases {
        assert_eq!(
            probe.call("probe_parse_fmt_summary", &["dot", src])?,
            rust_parse_fmt_summary(DotAssign, src),
            "(dot):\n{src}"
        );
    }
    let leg_src = "f(x: ?) -> ? {\n  local y = ?;\n  x + y\n}\n";
    assert_eq!(
        probe.call("probe_parse_fmt_summary", &["legacy", leg_src])?,
        rust_parse_fmt_summary(Legacy, leg_src),
    );
    let eq_cases: &[(&str, &str)] = &[
        ("f(x: ?) -> ? = ?;\n", "f(x: ?) -> ? = ?;\n"),
        ("f(x: ?) -> ? = ?;\n", "f(x: _) -> _ = ?;\n"),
        ("f(x: int) -> int = ?;\n", "f(x: int) -> int = 0;\n"),
        ("f(@erased x: int) -> int = 0;\n", "f(x: int) -> int = 0;\n"),
        (
            "@tag(k: k)\nf() -> int = 1;\n",
            "@tag(k:)\nf() -> int = 1;\n",
        ),
        (
            "f(m: [int]) = m as k -> v into k -> v;\n",
            "f(m: [int]) = m as (k -> v) into (k -> v);\n",
        ),
    ];
    for &(a, b) in eq_cases {
        let (mut ia, mut ib) = (Interner::new(), Interner::new());
        let oa = parse_module_with_mode(FileId(0), a, &mut ia, DotAssign);
        let ob = parse_module_with_mode(FileId(1), b, &mut ib, DotAssign);
        let s =
            ast_structurally_equal(&oa.arena, &ia, &oa.top_decls, &ob.arena, &ib, &ob.top_decls);
        let m = check_modules_structurally_equal_with_mode(
            &oa.arena,
            &ia,
            &oa.top_decls,
            &ob.arena,
            &ib,
            &ob.top_decls,
            DotAssign,
        )
        .is_ok();
        assert_eq!(
            probe.call("probe_ast_eq", &["dot", a, b])?,
            format!("{}|{}", u8::from(s), u8::from(m))
        );
    }

    let iface_src = "interface A { x: int }\ninterface B { import A, y: bool }\ninterface C { import B, x: int, z: int }\ninterface Cyc1 { import Cyc2, a: int }\ninterface Cyc2 { import Cyc1, b: int }\n";
    let mut it_if = Interner::new();
    let out_if = parse_module_with_mode(FileId(0), iface_src, &mut it_if, DotAssign);
    let mut want_if = String::new();
    for raw in 0..out_if.arena.decl_count() {
        if let Some(Decl::Interface { name, members, .. }) = out_if.arena.decl(DeclId(raw as u32)) {
            let inh: Vec<_> = out_if
                .arena
                .inherited_interface_fields(*name)
                .into_iter()
                .map(|(s, _)| it_if.resolve_or_empty(s))
                .collect();
            let imp: Vec<_> = out_if
                .arena
                .interface_imported_field_bindings(members)
                .into_iter()
                .map(|(s, _, _)| it_if.resolve_or_empty(s))
                .collect();
            want_if.push_str(&format!(
                "{}:{}/{};",
                it_if.resolve_or_empty(*name),
                inh.join(","),
                imp.join(",")
            ));
        }
    }
    assert_eq!(probe.call("probe_iface_fields", &[iface_src])?, want_if);
    let pc_src = "f() {\n  @note\n  .k = 1;\n}\ng() -> int = loop {\n  initial s = 0;\n  _ = loop {\n    for s in 0..<2 { s' = s + 1; };\n    s' = s + 1;\n  };\n  s\n};\n";
    let mut it_pc = Interner::new();
    let out_pc = parse_module_with_mode(FileId(0), pc_src, &mut it_pc, DotAssign);
    let exp_cnt: usize = (0..out_pc.arena.stmt_count())
        .map(|i| out_pc.arena.stmt_exposed_names(StmtId(i as u32)).len())
        .sum();
    let outer_cnt: usize = (0..out_pc.arena.expr_count())
        .filter(|&i| matches!(out_pc.arena.expr(ExprId(i as u32)), Some(Expr::Loop { .. })))
        .map(|i| {
            analyze_loop_syntax_ext(&out_pc.arena, &it_pc, ExprId(i as u32))
                .outer_loop_updates
                .len()
        })
        .sum();
    assert_eq!(
        probe.call("probe_phase_c_extras", &[pc_src])?,
        format!("{}|{exp_cnt}|{outer_cnt}", out_pc.errors.len())
    );
    for rb in [
        "escaped \\`backtick\\` token and another long word sequence here",
        "nested [a [b] (c (d))] spans and unmatched ] ) trailing words here",
    ] {
        assert_eq!(
            probe.call("probe_reflow", &[rb])?,
            reflow_comment_block("//", &[rb], 0, 40).join("\n")
        );
    }
    assert_eq!(
        probe.call("probe_hardening_syntax", &[])?,
        "1|0,-42,9876543210|alpha,alpha,bravo,charlie,delta|3|3"
    );
    let ug = CompiledProbe::build(&ws.0, "ug_probe.zed", UG_PROBE_SRC, &["probe_ug_f32_bits"])?;
    let (f32_spec, f32_input) = ("struct Num grammar { v: f32 }\n", "7.038531e-26");
    let doc = CompiledUserGrammar::compile(&parse_user_grammar_spec(f32_spec)?)?
        .parse_text("Num", f32_input)?;
    let vid = doc.field_by_name(doc.root, "v").ok_or("missing v")?;
    let Some(ParsedNode::Scalar(ScalarValue::F32Bits(b))) = doc.node(vid) else {
        return Err("not f32".into());
    };
    assert_eq!(
        ug.call("probe_ug_f32_bits", &[f32_spec, "Num", f32_input])?,
        b.to_string()
    );
    Ok(())
}

const TYPES_PROBE_SRC: &str = r##"//! Differential probe for synced `zed/selfhost/types/` deltas.
import domains.congruence.{Congruence}; import domains.interval.{iv_from_i64, iv_top}; import domains.product.{IntDomain, dp_reduce};
import ds.id.{int_to_str}; import intern.interner.{interner_intern, interner_new};
import types.arena.{ty_arena_new}; import types.arena_ctors.{arena_array, arena_array_exact_len, arena_func, arena_int_interval, arena_morphism, arena_tuple};
import types.arena_node.{RecordField, TypeId, arena_unfolded_mu}; import types.arena_ops.{ty_diff, ty_inter, ty_neg, ty_union};
import types.coll.key_valid.{is_valid_key_type, is_valid_key_type_declared_fields}; import types.coll_lookup.{classify_lookup};
import types.coll_rules.{arena_range, is_finite_collection, is_finite_iterable, is_finite_type, is_provably_infinite_domain};
import types.empty.{is_empty}; import types.mu.{arena_mu, mu_var}; import types.print.{format_type};
import types.facet.{FacetArg, facet_arg_display, facet_error_display, facet_registry_get_by_name, facet_registry_id_by_name, facet_registry_lookup_lang_fact, facet_registry_with_prelude, language_defined_facts, prelude_facet_count};
import types.facet.arg.{FacetNamedField}; import types.facet.lattice.{lattice_new}; import types.facet.types.{facet_id_display};
import types.int_set_cover.{filter_ap_by_moduli, filter_general_by_moduli}; import types.int_set_cover_sweep.{ModResidues, point_covered_by_mods};
import types.int_set_diff.{int_diff_is_empty}; import types.int_set_index.{neg_cong_index_build, neg_cong_index_contains_elem};
import types.int_set_index_math.{combined_density_lt_one_impl, count_class_in_interval_impl};
import types.union.cover_find.{cover_index_find_covering}; import types.union_tracker_cover.{cover_index_new, cover_index_record};
import types.interval_set.{ClosedInterval, cis_contains, cis_diff, cis_from_intervals, cis_intersect, cis_interval_count, cis_total_len, cis_union, i64_max, i64_min};
import types.interval_set_arena.{extract_i64_interval_set, interval_set_to_type};
import types.quant.error.{quant_type_error_display}; import types.quant.fixed.{FixedSpec, fixed_spec_max_raw, fixed_spec_min_raw};
import types.quant.scale.{quant_scale_display}; import types.quant.spec.{quant_spec_new};
import types.record.{rec_closed, rec_open, rec_project_field, rec_with_fields};
probe_idempotent_write_and_registry(query: Utf8String) -> Utf8String {
  reg = facet_registry_with_prelude();
  lf_hit = match facet_registry_lookup_lang_fact(reg, query) { #none -> "N", lf -> lf.name ++ ":" ++ int_to_str(lf.targets.bits) };
  pf_hit = match facet_registry_get_by_name(reg, query) { #none -> "N", fd -> fd.name ++ ":" ++ int_to_str(fd.targets.bits) ++ ":" ++ facet_id_display(fd.id) };
  id_hit = match facet_registry_id_by_name(reg, query) { #none -> "N", fid -> facet_id_display(fid) };
  int_to_str(prelude_facet_count()) ++ "|" ++ int_to_str(language_defined_facts().len) ++ "|" ++ lf_hit ++ "|" ++ pf_hit ++ "|" ++ id_hit
}
probe_interval_and_bf4_and_phase_c() -> Utf8String {
  s1 = cis_from_intervals([ClosedInterval(lo: 0, hi: 31), ClosedInterval(lo: 92, hi: 92), ClosedInterval(lo: 127, hi: 127), ClosedInterval(lo: 128, hi: 159), ClosedInterval(lo: 8234, hi: 8238), ClosedInterval(lo: i64_max(), hi: i64_max())]);
  s2 = cis_from_intervals([ClosedInterval(lo: 10, hi: 130), ClosedInterval(lo: i64_min(), hi: i64_min())]);
  u = cis_union(s1, s2); inter = cis_intersect(s1, s2); diff = cis_diff(s1, s2);
  b_hits = (if cis_contains(s1, 128) then "1" else "0") ++ (if cis_contains(s1, 93) then "1" else "0") ++ (if cis_contains(s1, i64_max()) then "1" else "0");
  iv_res = interval_set_to_type(ty_arena_new(), s1); rt_cnt = match extract_i64_interval_set(iv_res.arena, iv_res.id) { #none -> -1, cs -> cis_interval_count(cs) };
  ro = rec_open(iv_res.arena, [RecordField(name: 1, ty: iv_res.arena.int_ty)]); rc = rec_closed(ro.arena, [RecordField(name: 1, ty: ro.arena.bool_ty)]);
  arr_o = arena_array(rc.arena, ro.id); rng_inf = arena_range(arr_o.arena, arr_o.arena.int_ty.raw); rng_fin = arena_range(rng_inf.arena, rng_inf.arena.bool_ty.raw);
  kv = (match is_valid_key_type(rng_fin.arena, ro.id.raw) { #containsFunction -> "F", _ -> "X" }) ++ (match is_valid_key_type_declared_fields(rng_fin.arena, ro.id.raw) { #valid -> "V", _ -> "X" }) ++ (match is_valid_key_type(rng_fin.arena, rc.id.raw) { #valid -> "V", _ -> "X" }) ++ (if is_finite_type(rng_fin.arena, rc.id.raw) then "1" else "0") ++ (if is_finite_type(rng_fin.arena, ro.id.raw) then "1" else "0") ++ (if is_finite_collection(rng_fin.arena, arr_o.id.raw) then "1" else "0") ++ (if is_finite_iterable(rng_fin.arena, arr_o.id.raw) then "1" else "0") ++ (if is_finite_iterable(rng_fin.arena, rng_inf.id) then "1" else "0") ++ (if is_finite_iterable(rng_fin.arena, rng_fin.id) then "1" else "0") ++ (if is_provably_infinite_domain(rng_fin.arena, rng_fin.arena.int_ty.raw) then "1" else "0");
  n_int = ty_neg(rng_fin.arena, rng_fin.arena.int_ty); n_bool = ty_neg(n_int.arena, n_int.arena.bool_ty);
  all_neg = ty_inter(n_bool.arena, [n_int.id, n_bool.id]); lk_neg = classify_lookup(all_neg.arena, all_neg.id.raw, all_neg.arena.int_ty.raw);
  arr_len2 = arena_array_exact_len(lk_neg.arena, lk_neg.arena.int_ty, 2); idx0 = arena_int_interval(arr_len2.arena, iv_from_i64(0, 0));
  mp = arena_morphism(idx0.arena, idx0.arena.int_ty, idx0.arena.bool_ty, true); un_recv = ty_union(mp.arena, [arr_len2.id, mp.id]);
  lk_un = classify_lookup(un_recv.arena, un_recv.id.raw, idx0.id.raw);
  lk_tag = (match lk_neg.outcome { #invalidReceiver -> "I", _ -> "X" }) ++ (match lk_un.outcome { #fallible((_, #notFound)) -> "FN", #total(_) -> "T", _ -> "X" });
  f1 = arena_func(lk_un.arena, [lk_un.arena.int_ty], lk_un.arena.int_ty); f2 = arena_func(f1.arena, [f1.arena.bool_ty], f1.arena.bool_ty);
  fn_neg = arena_func(f2.arena, [f2.arena.str_ty], f2.arena.int_ty); f_inter = ty_inter(fn_neg.arena, [f1.id, f2.id]); f_diff = ty_diff(f_inter.arena, f_inter.id, fn_neg.id);
  fn_emp = match is_empty(f_diff.arena, f_diff.id.raw) { #ok(b) -> if b then "1" else "0", #refusal(_) -> "R" };
  deep_arg = loop i { initial .a: FacetArg = #named([FacetNamedField(key: "k", val: #int(7))]); while i < 6; a' = #list([a]); }.a;
  arg_s = facet_arg_display(deep_arg); lat_e = match lattice_new([], 0, [], [], #none, #none, #none) { #err(e) -> facet_error_display(e), #ok(_) -> "OK" };
  (it0, sym_x) = interner_intern(interner_new(), "X"); mu_v = mu_var(f_diff.arena, 0);
  mu_built = loop i { initial .ar = mu_v.arena; initial .cur = mu_v.id; while i < 5; tp = arena_tuple(ar, [ar.int_ty, TypeId(raw: cur)]); step = match arena_mu(tp.arena, true, sym_x.raw, tp.id.raw) { #ok(o) -> (o.arena, o.id), #err(_) -> (tp.arena, cur) }; (nar, ncur) = step; ar' = nar; cur' = ncur; };
  mu_s = format_type(mu_built.ar, it0, mu_built.cur);
  qs = quant_scale_display(#perTensor(#f16, #symmetric)) ++ ";" ++ quant_scale_display(#mx(32, #e8m0)) ++ ";" ++ quant_scale_display(#nvFp4(16, #fp8E4M3, #f32));
  q_err = match quant_spec_new(#fp4E2M1, #mx(32, #f16), #nearestEven) { #err(e) -> quant_type_error_display(e), #ok(_) -> "OK" };
  fs0 = FixedSpec(int_bits: 0, frac_bits: 0, signed: true); fs_s = int_to_str(fixed_spec_min_raw(fs0)) ++ ":" ++ int_to_str(fixed_spec_max_raw(fs0));
  rw = rec_with_fields(mu_built.ar, rc.id, [RecordField(name: 1, ty: mu_built.ar.int_ty), RecordField(name: 1, ty: mu_built.ar.str_ty)]);
  rw_p = match rw.ty { #none -> "N", tid -> match rec_project_field(rw.arena, tid, 1).ty { #none -> "N", ft -> format_type(rw.arena, it0, ft.raw) } };
  m0_cnt = count_class_in_interval_impl(10, 20, 0, 15); m0_den = if combined_density_lt_one_impl(Congruence(modulus: 2, residue: 0), [Congruence(modulus: 0, residue: 4)]) then "1" else "0";
  z_map = Map().set(2, true); ap_rem = filter_ap_by_moduli([0, 2, 4], 2, [ModResidues(modulus: 0, residues: z_map)]); gen_rem = filter_general_by_moduli([0, 2, 4], [ModResidues(modulus: 0, residues: z_map)]);
  r_even = dp_reduce(iv_top(), Congruence(modulus: 2, residue: 0)); r_odd = dp_reduce(iv_top(), Congruence(modulus: 2, residue: 1)); r_all = dp_reduce(iv_top(), Congruence(modulus: 1, residue: 0));
  d_even = IntDomain(interval: r_even.interval, congruence: r_even.congruence, finite: #none); d_odd = IntDomain(interval: r_odd.interval, congruence: r_odd.congruence, finite: #none); d_all = IntDomain(interval: r_all.interval, congruence: r_all.congruence, finite: #none);
  cong_dup = match int_diff_is_empty([d_all], [d_even, d_even, d_odd]) { #ok(b) -> if b then "1" else "0", #err(_) -> "E" };
  int_to_str(cis_interval_count(s1)) ++ "|" ++ int_to_str(cis_total_len(u)) ++ "|" ++ int_to_str(cis_total_len(inter)) ++ "|" ++ int_to_str(cis_total_len(diff)) ++ "|" ++ b_hits ++ "|" ++ int_to_str(rt_cnt) ++ "|" ++ kv ++ "|" ++ lk_tag ++ "|" ++ fn_emp ++ "|" ++ arg_s ++ "|" ++ lat_e ++ "|" ++ mu_s ++ "|" ++ qs ++ "|" ++ q_err ++ "|" ++ fs_s ++ "|" ++ rw_p ++ "|" ++ int_to_str(m0_cnt) ++ "|" ++ m0_den ++ "|" ++ int_to_str(ap_rem.len) ++ "|" ++ int_to_str(gen_rem.len) ++ "|" ++ cong_dup
}
probe_hardening_types() -> Utf8String {
  // Finding 1: >= 4 modulus-0 singletons promoted into `bounded_heavy_by_mod` (including negative `-1`).
  mk_s = (x: int) -> IntDomain(interval: iv_from_i64(x, x), congruence: Congruence(modulus: 0, residue: x), finite: #none);
  idx = neg_cong_index_build([mk_s(-1), mk_s(1), mk_s(2), mk_s(3), mk_s(4), mk_s(5)]);
  f1 = (if neg_cong_index_contains_elem(idx, -1) then "1" else "0") ++ (if neg_cong_index_contains_elem(idx, 1) then "1" else "0") ++ (if neg_cong_index_contains_elem(idx, 2) then "1" else "0") ++ (if neg_cong_index_contains_elem(idx, 5) then "1" else "0") ++ (if neg_cong_index_contains_elem(idx, 0) then "1" else "0") ++ (if neg_cong_index_contains_elem(idx, 6) then "1" else "0");
  // Finding 2: `point_covered_by_mods` with `modulus == 0` singletons + positive modulus.
  mods = [ModResidues(modulus: 0, residues: Map().set(-1, true).set(42, true)), ModResidues(modulus: 3, residues: Map().set(1, true))];
  f2 = (if point_covered_by_mods(-1, mods) then "1" else "0") ++ (if point_covered_by_mods(42, mods) then "1" else "0") ++ (if point_covered_by_mods(7, mods) then "1" else "0") ++ (if point_covered_by_mods(0, mods) then "1" else "0") ++ (if point_covered_by_mods(8, mods) then "1" else "0");
  // Iterative DAG-memoized `arena_mu_unfold`: depth-40 DAG (2^40 paths if unmemoized!).
  v0 = mu_var(ty_arena_new(), 0);
  dag = loop i { initial .ar = v0.arena; initial .cur = v0.id; while i < 40; tp = arena_tuple(ar, [TypeId(raw: cur), TypeId(raw: cur)]); ar' = tp.arena; cur' = tp.id.raw; };
  (mu_ar, mu_ok) = match arena_mu(dag.ar, false, 0, dag.cur) { #err(_) -> (dag.ar, "0"), #ok(o) -> (o.arena, match arena_unfolded_mu(o.arena, TypeId(raw: o.id)) { #none -> "0", _ -> "1" }) };
  // AVL `CoverIndex` with 20 disjoint intervals inserted in descending order.
  cv = loop i { initial .ar = mu_ar; initial .ci = cover_index_new(false, 0); while i < 20; k = 19 - i; r = arena_int_interval(ar, iv_from_i64(k * 4, k * 4 + 1)); ar' = r.arena; ci' = cover_index_record(ci, r.arena, k, r.id.raw); };
  q1 = arena_int_interval(cv.ar, iv_from_i64(16, 16)); f_pt = cover_index_find_covering(cv.ci, q1.arena, q1.id.raw);
  q2 = arena_int_interval(f_pt.arena, iv_from_i64(8, 17)); f_sp = cover_index_find_covering(cv.ci, q2.arena, q2.id.raw);
  q3 = arena_int_interval(f_sp.arena, iv_from_i64(18, 18)); f_ms = cover_index_find_covering(cv.ci, q3.arena, q3.id.raw);
  join_i = (xs: [int]) -> loop j { initial .s = ""; while j < xs.len; s' = s ++ (if j > 0 then "," else "") ++ int_to_str(xs[j] else #outOfBounds -> -1); }.s;
  f1 ++ "|" ++ f2 ++ "|" ++ mu_ok ++ "|" ++ join_i(f_pt.arms) ++ ";" ++ join_i(f_sp.arms) ++ ";" ++ join_i(f_ms.arms)
}
main() -> int = 0;"##;

#[test]
fn test_03_differential_types_interval_idempotent_write_and_phase_c() -> TestRes {
    let ws = stage_pkgs("types_diff", TY_PKGS)?;
    let probe = CompiledProbe::build(
        &ws.0,
        "types_probe.zed",
        TYPES_PROBE_SRC,
        &[
            "probe_idempotent_write_and_registry",
            "probe_interval_and_bf4_and_phase_c",
            "probe_hardening_types",
        ],
    )?;

    let reg = FacetRegistry::with_prelude();
    assert_eq!(
        (PRELUDE_FACET_COUNT, language_defined_facts().len()),
        (25, 35)
    );
    let mut queries: Vec<String> = language_defined_facts()
        .iter()
        .map(|f| f.name.to_owned())
        .collect();
    queries.extend(prelude_facet_defs().into_iter().map(|f| f.name));
    queries.extend([
        "idempotentWrite".to_owned(),
        "nonexistentFacet".to_owned(),
        String::new(),
    ]);
    for q in &queries {
        let lf = reg.lookup_lang_fact(q).map_or_else(
            || "N".to_owned(),
            |f| format!("{}:{}", f.name, f.targets.bits()),
        );
        let pf = reg.get_by_name(q).map_or_else(
            || "N".to_owned(),
            |f| format!("{}:{}:{}", f.name, f.targets.bits(), f.id),
        );
        let id = reg
            .id_by_name(q)
            .map_or_else(|| "N".to_owned(), |i| i.to_string());
        assert_eq!(
            probe.call("probe_idempotent_write_and_registry", &[q])?,
            format!("25|35|{lf}|{pf}|{id}")
        );
    }
    let iv = |lo, hi| ClosedInterval::new(lo, hi).ok_or("iv");
    let s1 = CanonicalIntervalSet::from_intervals([
        iv(0, 31)?,
        iv(92, 92)?,
        iv(127, 127)?,
        iv(128, 159)?,
        iv(8234, 8238)?,
        iv(i64::MAX, i64::MAX)?,
    ]);
    let s2 = CanonicalIntervalSet::from_intervals([iv(10, 130)?, iv(i64::MIN, i64::MIN)?]);
    let (u, inter, diff) = (s1.union(&s2), s1.intersect(&s2), s1.diff(&s2));
    let bit = |b: bool| if b { "1" } else { "0" };
    let b_hits = [
        bit(s1.contains(128)),
        bit(s1.contains(93)),
        bit(s1.contains(i64::MAX)),
    ]
    .concat();
    let mut a = TypeArena::new();
    let iv_ty = interval_set_to_type(&mut a, &s1);
    let rt_cnt =
        extract_i64_interval_set(&a, iv_ty).map_or(-1isize, |cs| cs.interval_count() as isize);
    let (ro, rc) = (
        a.record([(SymId(1), a.int_ty)]),
        a.closed_record([(SymId(1), a.bool_ty)]),
    );
    let (arr_o, rng_inf, rng_fin) = (a.array(ro), a.range(a.int_ty), a.range(a.bool_ty));
    let tag = |ok: bool, y: &'static str| if ok { y } else { "X" };
    let kv = [
        tag(
            is_valid_key_type(&a, ro) == KeyValidity::ContainsFunction,
            "F",
        ),
        tag(
            is_valid_key_type_declared_fields(&a, ro) == KeyValidity::Valid,
            "V",
        ),
        tag(is_valid_key_type(&a, rc) == KeyValidity::Valid, "V"),
        bit(is_finite_type(&a, rc)),
        bit(is_finite_type(&a, ro)),
        bit(is_finite_collection(&a, arr_o)),
        bit(is_finite_iterable(&a, arr_o)),
        bit(is_finite_iterable(&a, rng_inf)),
        bit(is_finite_iterable(&a, rng_fin)),
        bit(is_provably_infinite_domain(&a, a.int_ty)),
    ]
    .concat();
    let (int_ty, str_ty) = (a.int_ty, a.str_ty);
    let (n_int, n_bool) = (a.neg(int_ty), a.neg(a.bool_ty));
    let all_neg = a.inter([n_int, n_bool]);
    let lk_neg = classify_lookup(&mut a, all_neg, int_ty);
    let arr_len2 = a.array_len(a.int_ty, IntDomain::singleton(Int::from(2)));
    let idx0 = a.int_interval(Interval::from_i64(0, 0));
    let mp = a.morphism(a.int_ty, a.bool_ty, true);
    let un_recv = a.union([arr_len2, mp]);
    let lk_un = classify_lookup(&mut a, un_recv, idx0);
    let lk_u = match lk_un {
        LookupOutcome::Fallible {
            miss: MissAtomKind::NotFound,
            ..
        } => "FN",
        LookupOutcome::Total(_) => "T",
        _ => "X",
    };
    let lk_tag = format!(
        "{}{lk_u}",
        tag(lk_neg == LookupOutcome::InvalidReceiver, "I")
    );
    let (f1, f2, fn_neg) = (
        a.func([a.int_ty], a.int_ty),
        a.func([a.bool_ty], a.bool_ty),
        a.func([a.str_ty], a.int_ty),
    );
    let f_inter = a.inter([f1, f2]);
    let f_diff = a.diff(f_inter, fn_neg);
    let fn_emp = u8::from(SubtypeChecker::new(&a).is_empty(f_diff)?);
    let mut deep_arg = FacetArg::Named(vec![("k".to_owned(), FacetArg::Int(7))]);
    for _ in 0..6 {
        deep_arg = FacetArg::List(vec![deep_arg]);
    }
    let lat_e = FiniteLattice::new(vec![], 0, vec![], vec![], None, None, None)
        .err()
        .ok_or("EmptyLattice")?
        .to_string();
    let mut it0 = Interner::new();
    let sym_x = it0.intern("X");
    let mut mu_cur = a.mu_var(0);
    for _ in 0..5 {
        let tup = a.tuple([int_ty, mu_cur]);
        mu_cur = a.mu(Some(sym_x), tup)?;
    }
    let mu_s = format_type(&a, &it0, mu_cur);
    let (pt, mx, nv) = (
        QuantScale::PerTensor {
            scale_type: ScaleCarrier::F16,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantScale::NvFp4 {
            block_size: 16,
            scale_type: ScaleCarrier::Fp8E4M3,
            outer_type: ScaleCarrier::F32,
        },
    );
    let qs = format!("{pt};{mx};{nv}");
    let bad_mx = QuantScale::Mx {
        block_size: 32,
        scale_type: ScaleCarrier::F16,
    };
    let q_err = QuantSpec::new(QuantElem::Fp4E2M1, bad_mx, QuantRounding::NearestEven)
        .err()
        .ok_or("InvalidMxSpec")?
        .to_string();
    let fs0 = FixedSpec {
        int_bits: 0,
        frac_bits: 0,
        signed: true,
    };
    let fs_s = format!("{}:{}", fs0.min_raw(), fs0.max_raw());
    let rw =
        record_with_fields(&mut a, rc, &[(SymId(1), int_ty), (SymId(1), str_ty)]).ok_or("rw")?;
    let rw_p = record_field_type(&mut a, rw, SymId(1))
        .map_or_else(|| "N".into(), |ft| format_type(&a, &it0, ft));
    let mk_dom = |m: i64, r: i64| {
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(m), Int::from(r)),
            None,
        )
        .ok_or("dom")
    };
    let (d_even, d_odd, d_all) = (mk_dom(2, 0)?, mk_dom(2, 1)?, mk_dom(1, 0)?);
    let cong_dup = u8::from(int_diff_is_empty(
        &[d_all],
        &[d_even.clone(), d_even, d_odd],
    )?);
    let (ic, ul, il, dl) = (
        s1.interval_count(),
        u.total_len(),
        inter.total_len(),
        diff.total_len(),
    );
    let want = format!(
        "{ic}|{ul}|{il}|{dl}|{b_hits}|{rt_cnt}|{kv}|{lk_tag}|{fn_emp}|{deep_arg}|{lat_e}|{mu_s}|{qs}|{q_err}|{fs_s}|{rw_p}|1|1|2|2|{cong_dup}"
    );
    assert_eq!(probe.call("probe_interval_and_bf4_and_phase_c", &[])?, want);
    assert_eq!(
        probe.call("probe_hardening_types", &[])?,
        "111100|11100|1|4;2,3,4;"
    );
    Ok(())
}

fn assert_4way_elf_under_1mb(tag: &str, ws_root: &Path, src: &str, exp: &str) -> TestRes {
    let entry = ws_root.join(format!("{tag}.zed"));
    fs::write(&entry, src)?;
    let linked = load_linked(&entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] {e:?}"))?;
    let four = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert_eq!(four, [exp; 4]);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let cfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(tag, &linked, cfg, DotAssign)?;
    assert!(!unit.has_errors());
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!((jit_out.canonical.as_str(), jit_out.live_objects), (exp, 0));
    let out_dir = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(out_dir.0.join(tag)))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        let low = sym.to_ascii_lowercase();
        assert!(
            !COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|b| low.contains(&b.to_ascii_lowercase())),
            "[{tag}] `{sym}`"
        );
    }
    eprintln!(
        "[r8_delta_sync_syntax_types] {tag}: 4-way PASS ({exp}), ELF={} B",
        audit.total_bytes
    );
    Ok(())
}

const SYN_4WAY_SRC: &str = r##"//! 4-way differential harness for synced `zed/selfhost/syntax/`.
import intern.interner.{interner_intern, interner_new}; import span.types.{span_synthetic};
import syntax.ast.{arena_alloc_decl, arena_alloc_expr, arena_alloc_type, arena_new};
import syntax.ast.decl_item.{DeclInterface, InterfaceMemberField, InterfaceMemberImport};
import syntax.ast.remap.{RemapBinder, RemapClause, RemapOutLevel, remap_child_exprs};
import syntax.ast.spec_meta_arena.{arena_inherited_interface_fields, arena_interface_imported_field_bindings};
import syntax.format.prec.{expr_prec_of, head_unsafe_of, starts_with_block_of}; import syntax.format.prec_const.{prec_atom, prec_reduce};
main() -> int { sp = span_synthetic(); (i1, s_a) = interner_intern(interner_new(), "A"); (i2, s_b) = interner_intern(i1, "B"); (i3, s_x) = interner_intern(i2, "x"); (i4, s_y) = interner_intern(i3, "y"); (i5, s_m) = interner_intern(i4, "m"); (i6, s_k) = interner_intern(i5, "k"); (_i7, s_v) = interner_intern(i6, "v"); (a1, th1) = arena_alloc_type(arena_new(), #hole, sp); (a2, eh1) = arena_alloc_expr(a1, #hole, sp); (a3, em) = arena_alloc_expr(a2, #name(s_m), sp); (a4, ek) = arena_alloc_expr(a3, #name(s_k), sp); (a5, ev) = arena_alloc_expr(a4, #name(s_v), sp); rc = RemapClause(source: em, key_binders: [RemapBinder(name: s_k, span: sp)], input_tupled: false, val_binder: RemapBinder(name: s_v, span: sp), out_keys: [RemapOutLevel(label: #none, expr: ek, span: sp)], output_tupled: false, val_label: #none, out_val: ev, reducer: #none); (a6, erm) = arena_alloc_expr(a5, #remap(rc), sp); (a7, _da) = arena_alloc_decl(a6, #interface(DeclInterface(is_local: false, name: s_a, type_params: [], members: [#field(InterfaceMemberField(name: s_x, ty: th1, span: sp))])), sp); bm = [#import(InterfaceMemberImport(path: [s_a], args: [], span: sp)), #field(InterfaceMemberField(name: s_y, ty: th1, span: sp))]; (a8, _db) = arena_alloc_decl(a7, #interface(DeclInterface(is_local: false, name: s_b, type_params: [], members: bm)), sp); inh = arena_inherited_interface_fields(a8, s_b); imp = arena_interface_imported_field_bindings(a8, bm); ok = expr_prec_of(a8, eh1) == prec_atom() && expr_prec_of(a8, erm) == prec_reduce() && !head_unsafe_of(a8, erm) && !starts_with_block_of(a8, erm); if ok && remap_child_exprs(rc).len == 3 && inh.len == 2 && imp.len == 1 then 77 else 0 }"##;

const TY_4WAY_SRC: &str = r##"//! 4-way differential harness for synced `zed/selfhost/types/`.
import types.facet.{facet_arg_display, facet_registry_get_by_name, facet_registry_lookup_lang_fact, facet_registry_with_prelude, language_defined_facts, prelude_facet_count};
import types.interval_set.{ClosedInterval, cis_contains, cis_diff, cis_from_intervals, cis_total_len, cis_union};
import types.quant.fixed.{FixedSpec, fixed_spec_max_raw, fixed_spec_min_raw}; import types.quant.scale.{quant_scale_display};
main() -> int { reg = facet_registry_with_prelude(); lf_ok = match facet_registry_lookup_lang_fact(reg, "idempotentWrite") { #none -> false, _ -> true }; pf_ok = match facet_registry_get_by_name(reg, "idempotentWrite") { #none -> false, _ -> true }; s1 = cis_from_intervals([ClosedInterval(lo: 0, hi: 31), ClosedInterval(lo: 127, hi: 159)]); s2 = cis_from_intervals([ClosedInterval(lo: 16, hi: 47)]); u = cis_union(s1, s2); d = cis_diff(s1, s2); iv_ok = cis_contains(u, 40) && cis_total_len(u) == 81 && cis_total_len(d) == 49; qs_ok = quant_scale_display(#mx(32, #e8m0)) == "#mx(block: 32, scaleType: #e8m0)"; arg_ok = facet_arg_display(#list([#int(1), #bool(true)])) == "[1, true]"; fs0 = FixedSpec(int_bits: 0, frac_bits: 0, signed: true); fs_ok = fixed_spec_min_raw(fs0) == 0 && fixed_spec_max_raw(fs0) == 0; if prelude_facet_count() == 25 && language_defined_facts().len == 35 && lf_ok && pf_ok && iv_ok && qs_ok && arg_ok && fs_ok then 88 else 0 }"##;

const TY_M0_4WAY_SRC: &str = concat!(
    "//! 4-way differential harness for `NegCongIndex`/`point_covered_by_mods` `m == 0` hardening.\n",
    "import domains.congruence.{Congruence}; import domains.interval.{iv_from_i64}; import domains.product.{IntDomain};\n",
    "import types.int_set_cover_sweep.{ModResidues, point_covered_by_mods}; import types.int_set_index.{neg_cong_index_build, neg_cong_index_contains_elem};\n",
    "main() -> int { mk = (x: int) -> IntDomain(interval: iv_from_i64(x, x), congruence: Congruence(modulus: 0, residue: x), finite: #none); ",
    "idx = neg_cong_index_build([mk(-1), mk(1), mk(2), mk(3), mk(4), mk(5)]); ms = [ModResidues(modulus: 0, residues: Map().set(-1, true))]; ",
    "if neg_cong_index_contains_elem(idx, -1) && neg_cong_index_contains_elem(idx, 2) && !neg_cong_index_contains_elem(idx, 9) && point_covered_by_mods(-1, ms) && !point_covered_by_mods(0, ms) then 89 else 0 }",
);

#[test]
fn test_04_four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let syn_ws = stage_pkgs("four_way_syn", SYN_PKGS)?;
    assert_4way_elf_under_1mb("delta_sync_syntax_4way", &syn_ws.0, SYN_4WAY_SRC, "int:77")?;
    let reflow_4way_src = "//! 4-way reflow.\nimport syntax.format.comment_reflow.{reflow_comment_block};\nmain() -> int = if reflow_comment_block(\"//\", [\"escaped \\\\`backtick\\\\` token and another long word sequence here\"], 0, 40).len >= 2 then 79 else 0;";
    assert_4way_elf_under_1mb(
        "delta_sync_syntax_reflow_4way",
        &syn_ws.0,
        reflow_4way_src,
        "int:79",
    )?;
    let ty_ws = stage_pkgs("four_way_ty", TY_PKGS)?;
    assert_4way_elf_under_1mb("delta_sync_types_4way", &ty_ws.0, TY_4WAY_SRC, "int:88")?;
    assert_4way_elf_under_1mb(
        "delta_sync_types_m0_4way",
        &ty_ws.0,
        TY_M0_4WAY_SRC,
        "int:89",
    )?;
    Ok(())
}
