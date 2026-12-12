#![forbid(unsafe_code)]
//! Mechanical delta-sync differential parity, hygiene, `0`-drift `CanonFmt(DotAssign)`, strict Pass-2
//! `ZedDoc`, live `.zed` mutation negative control, and 4-way stripped `< 1 MB` AOT ELF audit for
//! `zed/selfhost/check/{elab,block_check,gen,intrinsics,facet_wire}/**` <-> `crates/zed-check/src/`.

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{
    ElabReachRoots, build_frame_plan_from_theta, compute_live_top_decls,
    elaborate_unit_checked_with_roots, extract_unit_theta_plans,
};
use zed_check::facet_wire::scan_facet_use;
use zed_check::intrinsics::{
    E_INTRINSIC_RESTRICTED, E_INTRINSIC_SIGNATURE_MISMATCH, E_TARGET_QUERY_REQUIRES_EQUIVALENT,
    IntrinsicCheckConfig, check_unit_intrinsics,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::RtContext;
use zed_span::{FileId, SourceMap};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::par_fold_flags;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const OWNED_SUBS: [&str; 5] = ["elab", "block_check", "gen", "intrinsics", "facet_wire"];
const STAGE_PKGS: [&str; 13] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "diag", "span", "hash",
    "ds", "intern", "num",
];

const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

const BANNED_SUBS: [&str; 5] = ["TO~DO", "FIX~ME", "zz~_", "/ho~me/", "else _~ ->"];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn selfhost_dir() -> PathBuf {
    repo_root().join("zed/selfhost")
}

fn check_selfhost_dir() -> PathBuf {
    selfhost_dir().join("check")
}

fn check_rust_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src")
}

fn owned_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let base = check_selfhost_dir();
    let mut out = Vec::new();
    for sub in OWNED_SUBS {
        let top = base.join(format!("{sub}.zed"));
        if top.is_file() {
            out.push(top);
        }
        let dir = base.join(sub);
        if dir.is_dir() {
            out.extend(discover_zed_files(&dir)?);
        }
    }
    out.sort();
    Ok(out)
}

fn owned_rust_prod_files() -> Result<BTreeSet<String>, Box<dyn Error>> {
    let src_root = check_rust_dir();
    let mut out = BTreeSet::new();
    let mut stack = Vec::new();
    for sub in OWNED_SUBS {
        let top = src_root.join(format!("{sub}.rs"));
        if top.is_file() {
            out.insert(format!("{sub}.rs"));
        }
        let dir = src_root.join(sub);
        if dir.is_dir() {
            stack.push(dir);
        }
    }
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let p = ent?.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|e| e == "rs")
                && !p
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("_tests.rs") || n == "tests.rs")
            {
                let rel = p.strip_prefix(&src_root)?;
                out.insert(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    Ok(out)
}

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-delta-check-b-{tag}-{}-{seq}",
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
            for src in discover_zed_files(&pdir)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(name);
        fs::write(&p, src)?;
        Ok(p)
    }

    fn mutate_check(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join("check").join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn run_ws_probe(ws: &StagedWs, name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let entry = ws.write_entry(name, src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "[{name}] load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let (p, r, t) =
        check_module_source_with_config(FileId(0), &linked, &mut it, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty() && r.errors.is_empty(),
        "[{name}] {:?} {:?}",
        p.errors,
        r.errors
    );
    if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw(name, &linked);
        return Err(render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain).into());
    }
    let main_def = r
        .defs
        .iter_enumerated()
        .find(|(_, d)| d.is_top && it.resolve_or_empty(d.name) == "main")
        .map(|(id, _)| id)
        .ok_or_else(|| format!("[{name}] missing main"))?;
    let rts = ElabReachRoots::Explicit(vec![main_def]);
    let elab = elaborate_unit_checked_with_roots(&p.arena, &p.top_decls, &r, &t, &[], &rts, &it)?;
    let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &it)?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Fast,
        atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let main_sym = it.get("main").ok_or("missing main sym")?;
    let mut rt = RtContext::default();
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
    rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "[{name}] Perceus RC leak");
    match &val {
        Value::Int(i) => Ok(i.to_string()),
        other => Ok(format!("{other:?}")),
    }
}

fn check_dot_src(src: &str) -> Result<(Vec<String>, Vec<String>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "dot_chk",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let (mut errs, mut warns) = (Vec::new(), Vec::new());
    for d in unit.diagnostics.as_slice() {
        let c = d.code.0.to_owned();
        if matches!(d.severity, zed_diag::Severity::Warning) {
            warns.push(c);
        } else {
            errs.push(c);
        }
    }
    Ok((errs, warns))
}

fn assert_4way_elf(tag: &str, linked: &str, expected_surface: &str) -> TestRes {
    let rep = verify_differential_with_mode(
        tag,
        linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    assert!(rep.max_check_executions <= 1, "{tag}: check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB ({})",
        rep.aot_size_bytes
    );

    let unit =
        compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diags:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected_surface, "[{tag}] JIT mismatch");
    assert_eq!(jit_out.canonical, rep.aot_canonical, "[{tag}] JIT != AOT");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] Perceus RC leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed-check-b-elf-{tag}-{}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&dir)?;
    let bin = dir.join("check_b_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_dir_all(&dir);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES, "{tag}: >= 1 MB");
    assert_eq!(audit.debug_bytes, 0, "{tag}: debug bytes != 0");
    assert_eq!(elf.debug_bytes, 0, "{tag}: elf debug bytes != 0");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "{tag}: RPATH");
    let bad: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            ["zed_syntax", "zed_check", "cranelift"]
                .iter()
                .any(|c| n.contains(c))
        })
        .collect();
    assert!(bad.is_empty(), "{tag}: compiler symbols {bad:?}");
    eprintln!(
        "[r8_delta_sync_check_b] {tag}: stripped={} B debug=0 B rpaths=0 live_objects=0",
        elf.total_bytes
    );
    Ok(())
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
        !matches!(first, Some("import" | "struct" | "type" | "interface"))
            && l.contains('(')
            && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && (lines[end - 1].trim().is_empty() || lines[end - 1].starts_with("///"))
        {
            end -= 1;
        }
        assert!(end - start <= 80, "{rel}:{}: fn > 80 LOC", start + 1);
    }
}

#[test]
fn owned_check_b_hygiene_canon_fmt_mirrors_and_strict_zeddoc() -> TestRes {
    let base = check_selfhost_dir();
    let files = owned_zed_files()?;
    assert!(
        files.len() >= 250,
        "expected >= 250 owned check-b files, got {}",
        files.len()
    );
    let banned_words: Vec<String> = BANNED_WORDS
        .replace('~', "")
        .split_whitespace()
        .map(ToOwned::to_owned)
        .collect();
    let banned_subs = BANNED_SUBS.map(|s| s.replace('~', ""));

    let mut mirrored = BTreeSet::new();
    let mut doc_mods = Vec::with_capacity(files.len());
    let doc_cfg = DocSiteConfig {
        document_private: true,
        syntax_mode: SyntaxMode::DotAssign,
        ..DocSiteConfig::default()
    };

    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
        assert!(src.starts_with("//!"), "{rel}: missing //! header");
        let lower = src.to_ascii_lowercase();
        for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
            assert!(
                !banned_words.iter().any(|b| b == tok),
                "{rel}: banned `{tok}`"
            );
        }
        for sub in &banned_subs {
            assert!(!src.contains(sub.as_str()), "{rel}: banned `{sub}`");
        }
        let mut has_mirror = false;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            if let Some(tail) = line.split("Mirrors:").nth(1) {
                for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                    if let Some(m) = tok.strip_prefix("crates/zed-check/src/") {
                        mirrored.insert(m.trim_end_matches('.').to_owned());
                        has_mirror = true;
                    }
                }
            }
        }
        assert!(has_mirror, "{rel}: missing `Mirrors:` line");
        for (idx, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{}: > 110 cols", idx + 1);
            assert!(!line.contains('\t'), "{rel}:{}: tab", idx + 1);
            assert!(
                !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel}:{}: block-level `local`",
                idx + 1
            );
        }
        check_max_fn_loc(&rel, &src);

        let mode = SyntaxMode::DotAssign;
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
        assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
        let c1 = format_source_canonical_with_mode(FileId(0), &src, mode)?;
        let c2 = format_source_canonical_with_mode(FileId(1), &c1.formatted, mode)?;
        assert_eq!(c1.formatted, c2.formatted, "{rel}: CanonFmt not idempotent");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &c1.formatted, &mut i2, mode);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            mode,
        )
        .map_err(|m| format!("{rel}: AST drift: {m:?}"))?;
        assert!(!c1.changed, "{rel}: CanonFmt(DotAssign) drift");

        let mp = format!(
            "check.{}",
            rel.trim_end_matches(".zed").replace(['/', '\\'], ".")
        );
        let dm = extract_doc_module_source("check", &mp, &rel, &src, doc_cfg)?;
        doc_mods.push(dm);
    }

    let rust_files = owned_rust_prod_files()?;
    let missing: Vec<&String> = rust_files.difference(&mirrored).collect();
    assert!(
        missing.is_empty(),
        "unmirrored Rust check-b files: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.difference(&rust_files).collect();
    assert!(stale.is_empty(), "stale Mirrors entries: {stale:?}");

    let rep = verify_doc_workspace(&DocWorkspace::from_modules(doc_mods), SyntaxMode::DotAssign)?;
    let doc_errs: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
    assert!(
        doc_errs.is_empty(),
        "ZedDoc --strict-links errors ({}):\n{}",
        doc_errs.len(),
        doc_errs.join("\n")
    );
    Ok(())
}

const ELAB_DELTA_PROBE: &str = r#"//! Differential parity probe exercising all synced `check.elab.*` Wave 1/2 & Phase-C deltas.
import check.elab.block_elab.stdio_push.{PORT_STATE_NAMES, stdio_push_port_sym};
import check.elab.block_plan.{expr_always_returns};
import check.elab.kernel_coll_corpus.{plan_kcoll_prim};
import check.elab.lower_ad_fin.{surface_to_zir_ad_kind};
import check.elab.lower_coll_corpus.{plan_coll_prim};
import check.elab.lower_expr_remap_key.{params_kp_zir_type, prefix_len_for_depth};
import check.elab.lower_ffi_meta.{classify_ast_ffi_prim};
import check.elab.lower_gen_tree.{emit_nested_carry_if_chain};
import check.elab.lower_is.{build_type_test_spec};
import check.elab.lower_linalg.{classify_prelude_linalg_op};
import check.elab.lower_ports.{OP_HEAP_ALLOC_BYTES, OP_HEAP_LIVE_OBJECTS, OP_PMU_CLOSE, OP_PMU_OPEN, OP_PMU_START, OP_PMU_STOP_READ, is_port_prelude_name, port_prelude_domain};
import check.elab.lower_r7_wire.{grammar_op_is_binary, store_op_kind_code};
import check.elab.lower_show_plan.{MAX_SHOW_DEPTH, classify_show_plan};
import check.elab.lower_stream_plan.{StreamOpPlan, stream_op_kind_code, stream_plan_collector_flush, stream_plan_collector_new, stream_plan_collector_record};
import check.elab.reduce_par_lower.{carrier_for_combiner, policy_code_for_carrier, strip_empty_atom};
import check.elab.reduce_plan.{par_fold_combiner_flag_op};
import check.elab.verify.{elab_delta_anchor_count};
import check.elab.zir_to_kernel.{zir_module_to_kernel_oracle};
import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};
import syntax.ast.{arena_alloc_expr, arena_alloc_stmt, arena_alloc_type, arena_new};
import syntax.ast.decl.{PushTarget};
import syntax.ast.expr.{ExprBlock, ExprIf};
import syntax.ast.ty_pat.{TypeApply};
import types.arena.{ty_arena_new};
import types.arena_ctors.{arena_array};
import zir.ir.{zir_module_new};

main() -> int {
  sp = span_synthetic();
  it0 = interner_new();
  (it1, s_log) = interner_intern(it0, "log");
  (it2, s_m) = interner_intern(it1, "m");
  (it3, s_emp) = interner_intern(it2, "empty");
  (it4, s_f64) = interner_intern(it3, "f64");
  (it5, s_ptr) = interner_intern(it4, "Ptr");
  a0 = arena_new();
  (a1, e_lit) = arena_alloc_expr(a0, #bool(true), sp);
  (a2, s_ret) = arena_alloc_stmt(a1, #return([e_lit]), sp);
  (a3, b_ret) = arena_alloc_expr(a2, #block(ExprBlock(stmts: [s_ret], tail: #none)), sp);
  (a4, b_no) = arena_alloc_expr(a3, #block(ExprBlock(stmts: [], tail: e_lit)), sp);
  (a5, if_both) = arena_alloc_expr(a4, #if(ExprIf(cond: e_lit, then_branch: b_ret, else_branch: b_ret)), sp);
  (a6, if_one) = arena_alloc_expr(a5, #if(ExprIf(cond: e_lit, then_branch: b_ret, else_branch: b_no)), sp);
  (a7, b_wrap) = arena_alloc_expr(a6, #block(ExprBlock(stmts: [], tail: if_both)), sp);
  b0 = if expr_always_returns(a7, b_wrap) && !expr_always_returns(a7, if_one) then 1 else 0;
  p_ok = PORT_STATE_NAMES.len == 10 && OP_PMU_OPEN == 90 && OP_PMU_START == 91 && OP_PMU_STOP_READ == 92
    && OP_PMU_CLOSE == 93 && OP_HEAP_ALLOC_BYTES == 94 && OP_HEAP_LIVE_OBJECTS == 95
    && is_port_prelude_name("pmu_open") && is_port_prelude_name("readBytes") && is_port_prelude_name("writeBytes")
    && !is_port_prelude_name("notAPort") && (port_prelude_domain("pmu_stop_read") else #none -> "") == "clock"
    && (port_prelude_domain("readFile") else #none -> "") == "fs"
    && (port_prelude_domain("storeBegin") else #none -> "") == "store";
  qual_log = stdio_push_port_sym(it5, PushTarget(path: [s_m, s_log], port: #none, keys: []));
  bare_log = stdio_push_port_sym(it5, PushTarget(path: [s_log], port: #none, keys: []));
  b1 = if p_ok && qual_log is not #none && bare_log is #none then 2 else 0;
  r_ok = par_fold_combiner_flag_op(#add) == 1 && par_fold_combiner_flag_op(#bitXor) == 9
    && (carrier_for_combiner(#f64, #add) else #none -> -1) == 2 && carrier_for_combiner(#f64, #bitXor) is #none
    && (policy_code_for_carrier(#compensated, 2, #add) else #none -> -1) == 1
    && (policy_code_for_carrier(#exact, 2, #add) else #none -> -1) == 2
    && policy_code_for_carrier(#exact, 1, #add) is #none && strip_empty_atom(#atomSym(s_emp), s_emp) is #none
    && strip_empty_atom(#union([#int, #atomSym(s_emp)]), s_emp) is #int;
  b2 = if r_ok then 4 else 0;
  c_ok = match plan_coll_prim(#arrayPush) { #simple(#arrayPush, false) -> true, _ -> false }
    && match plan_kcoll_prim(#mapNotContains) { #simple(#containsKey, true, true) -> true, _ -> false }
    && store_op_kind_code(#storeCommit) == 6 && grammar_op_is_binary(#parseBytes) && !grammar_op_is_binary(#parseText)
    && prefix_len_for_depth([(0, false), (1, false), (2, false)], 2) == 2
    && prefix_len_for_depth([(0, false), (#none, true)], 3) == 1
    && match params_kp_zir_type([#int, #str], 2, false) { #tuple(_) -> true, _ -> false };
  col0 = stream_plan_collector_new();
  col1 = stream_plan_collector_record(col0, 0, StreamOpPlan(kind: #zsetNew, static_arg1: #none, static_arg2: #none), [], 1);
  col2 = stream_plan_collector_record(col1, 0, StreamOpPlan(kind: #streamWindow, static_arg1: 10, static_arg2: 2), [1], 2);
  zm = stream_plan_collector_flush(col2, zir_module_new());
  b3 = if c_ok && stream_op_kind_code(#streamWindow) == 13 && zm.stream_plans.len == 1 then 8 else 0;
  ta0 = ty_arena_new();
  spec_ok = match build_type_test_spec(ta0, ta0.int_ty, false) { #none -> false, _ -> true };
  show_ok = MAX_SHOW_DEPTH == 12 && match classify_show_plan(ta0, it5, ta0.str_ty, 0) { #identityStr -> true, _ -> false };
  r_vec = arena_array(ta0, ta0.f64_ty);
  r_mat = arena_array(r_vec.arena, r_vec.id);
  la_ok = match classify_prelude_linalg_op(r_mat.arena, it5, "matmul", [r_mat.id, r_mat.id]) { #matmulDense(_, _, _, _) -> true, _ -> false };
  (a8, tf64) = arena_alloc_type(a7, #name([s_f64]), sp);
  (a9, tptr) = arena_alloc_type(a8, #apply(TypeApply(path: [s_ptr], args: [])), sp);
  ffi_ok = match classify_ast_ffi_prim(a9, tf64, it5, Set()) { #f64 -> true, _ -> false }
    && match classify_ast_ffi_prim(a9, tptr, it5, Set()) { #ptr -> true, _ -> false };
  zk_ok = match zir_module_to_kernel_oracle(zm, it5) { #ok(_) -> true, #err(_) -> false };
  _ = emit_nested_carry_if_chain;
  ad_ok = match surface_to_zir_ad_kind(#grad) { #grad -> true, _ -> false } && elab_delta_anchor_count() == 14;
  b4 = if spec_ok && show_ok && la_ok && ffi_ok && zk_ok && ad_ok then 16 else 0;
  b0 + b1 + b2 + b3 + b4
}
"#;

#[test]
fn rust_vs_zed_elab_delta_parity_and_live_mutation_control() -> TestRes {
    // Ground-truth Rust checks matching every bit in ELAB_DELTA_PROBE (expected = 31).
    let expected = 1 + 2 + 4 + 8 + 16;
    assert_eq!(par_fold_flags::op::ADD, 1);
    assert_eq!(par_fold_flags::op::BIT_XOR, 9);
    assert_eq!(par_fold_flags::carrier::F64, 2);
    assert_eq!(par_fold_flags::policy::COMPENSATED_F64, 1);
    assert_eq!(par_fold_flags::policy::EXACT_F64, 2);

    // Real Rust end-to-end elaboration of partial `if ... else if ...` loop carry-forward + `><` +
    // live-reachability tree-shaking + `theta_plans` / `frame_plans`.
    let carry_src = r#"
dead_unused(x: int) -> int = x * 999;

carry_chain(n: int) -> int = loop i {
  initial a = 0;
  initial b = 10;
  while i < n;
  if i == 0 {
    a' = a + 1;
  } else if i == 2 {
    a' = a + 5;
    b' = b + 2;
  };
  a + b
};

sum_arr(xs: [int]) -> int = xs >< (+) else #empty -> 0;

main() -> int = carry_chain(4) + sum_arr([1, 2, 3, 4]);
"#;
    let mut it = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), carry_src, &mut it, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty() && r.errors.is_empty() && t.diags.error_count() == 0,
        "carry_src diags: parse={:?} res={:?} ty={:?}",
        p.errors,
        r.errors,
        t.diags.as_slice()
    );
    let reach = compute_live_top_decls(
        &p.arena,
        &p.top_decls,
        &r,
        &t,
        &it,
        &ElabReachRoots::EntryAndExplicitExports,
    );
    assert_eq!(
        reach.callables_skipped, 1,
        "dead_unused must be tree-shaken"
    );
    let elab = elaborate_unit_checked_with_roots(
        &p.arena,
        &p.top_decls,
        &r,
        &t,
        &[],
        &ElabReachRoots::EntryAndExplicitExports,
        &it,
    )?;
    assert!(!elab.module.theta_plans.is_empty(), "theta_plans populated");
    let theta_plans = extract_unit_theta_plans(&p.arena, &t, &it)?;
    assert!(!theta_plans.is_empty(), "theta_plans extracted");
    for (_, tp) in &theta_plans {
        assert!(build_frame_plan_from_theta(tp, &it)?.is_some());
    }
    assert_4way_elf("elab_carry_and_reduce", carry_src, "28")?;

    // Run live pure-Zed selfhost probe.
    let ws = StagedWs::new("elab_parity")?;
    let got = run_ws_probe(&ws, "elab_probe.zed", ELAB_DELTA_PROBE)?;
    assert_eq!(
        got,
        expected.to_string(),
        "pure-Zed elab probe != Rust oracle"
    );

    // Live mutation negative control: break `OP_PMU_OPEN` inside `check/elab/lower_ports.zed`.
    ws.mutate_check(
        "elab/lower_ports.zed",
        "OP_PMU_OPEN: int = 90;",
        "OP_PMU_OPEN: int = 99;",
    )?;
    let mutated = run_ws_probe(&ws, "elab_probe_mut.zed", ELAB_DELTA_PROBE)?;
    assert_ne!(
        mutated,
        expected.to_string(),
        "mutating check/elab/lower_ports.zed MUST break differential parity"
    );
    Ok(())
}

const BLOCK_AND_GEN_PROBE: &str = r#"//! Differential parity probe for `check.block_check.*` and `check.gen.*` deltas.
import check.block_check.sinks.{is_builtin_void_sink_name, is_builtin_write_sink_name};
import check.block_check.types.{block_table_new};
import check.gen.boundary_sym.{SymBoundaryBox};
import check.gen.boundary_types.{SymAxisInterval, SymEndpoint, sym_ep_const};
import check.gen.indexed_bounds_env.{check_sym_boundary_collisions_env};
import check.gen.single_write.lattice.{next_write_state};
import check.s3_core.env.{CheckInputs, check_env_new, resolved_view_empty};
import domains.interval.{iv_from_i64};
import intern.interner.{SymId, interner_intern, interner_new};
import resolve.model.{DefInfo, ScopeId, UnitId};
import span.types.{span_synthetic};
import syntax.ast.{arena_new};
import types.arena_ctors.{arena_int_interval};

main() -> int {
  sp = span_synthetic();
  sinks_ok = is_builtin_void_sink_name("print") && is_builtin_void_sink_name("flush") && is_builtin_void_sink_name("store_commit")
    && !is_builtin_void_sink_name("writeFile") && !is_builtin_void_sink_name("storeCommit") && !is_builtin_void_sink_name("storeRollback")
    && is_builtin_write_sink_name("writeFile") && is_builtin_write_sink_name("storeCommit");
  b0 = if sinks_ok && !block_table_new().in_interface_law then 1 else 0;
  s_x = SymId(raw: 1);
  lat_ok = match next_write_state(#none, s_x, sp, #none, #sequential) {
    #none -> false,
    (st1, w1) -> match w1 { #none -> match next_write_state(st1, s_x, sp, #none, #sequential) { #none -> false, (_, w2) -> w2 is not #none }, _ -> false },
  };
  b1 = if lat_ok then 2 else 0;
  it0 = interner_new();
  (it1, sym_n) = interner_intern(it0, "n");
  env0 = check_env_new();
  rn = arena_int_interval(env0.arena, iv_from_i64(5, 10));
  env1 = env0 with { arena = rn.arena, def_types = env0.def_types.set(0, rn.id) };
  dn = DefInfo(name: sym_n, kind: #dkParam, visibility: #visLocal, unit: UnitId(raw: 0), scope: ScopeId(raw: 0), is_top: false, span: sp);
  inp1 = CheckInputs(ast: arena_new(), resolved: resolved_view_empty() with { defs = [dn] }, interner: it1, source: #none);
  box_a = SymBoundaryBox(axes: [SymAxisInterval(lo: sym_ep_const(0), hi: sym_ep_const(2))], span: sp);
  box_b = SymBoundaryBox(axes: [SymAxisInterval(lo: SymEndpoint(sym: sym_n, off: 0), hi: SymEndpoint(sym: sym_n, off: 2))], span: sp);
  box_c = SymBoundaryBox(axes: [SymAxisInterval(lo: SymEndpoint(sym: sym_n, off: 1), hi: SymEndpoint(sym: sym_n, off: 3))], span: sp);
  b2 = if check_sym_boundary_collisions_env(env1, inp1, [box_a, box_b]).len == 0 && check_sym_boundary_collisions_env(env1, inp1, [box_b, box_c]).len == 1 then 4 else 0;
  b0 + b1 + b2
}
"#;

#[test]
fn rust_vs_zed_block_check_dot_assign_12row_and_gen_single_write_parity() -> TestRes {
    // Positive rows of DotAssign 12-row trichotomy matrix + auto carry-forward + shadowed x' = x.
    for (label, src) in [
        (
            "form2_nested_lift",
            "f(c1: bool, c2: bool) = if c1 { k = 2; if c2 { .a = k; .b = 3; } else { .a = 4; .b = 5; } } else { .a = 6; .b = 7; };\nmain() -> int { r = f(true, false); r.a + r.b }\n",
        ),
        (
            "form3_hetero_union_and_outer_prime",
            "f(n: int) -> int | Utf8String | bool | #outOfBounds = loop i { initial acc = 0; while i < n; out = if i == 0 { acc' = acc + 1; \"hi\" } else if i == 1 { true } else { acc }; out };\nmain() -> int { r = f(3); match r { (v is int) -> v, _ -> 0 } }\n",
        ),
        (
            "shadowed_local_self_next",
            "f(c: bool, n: int) -> int = loop i { initial x = 0; while i < n; if c { x = i + 1; x' = x; }; x };\nmain() -> int = f(true, 4);\n",
        ),
        (
            "conditional_use_no_warn",
            "f(c: bool) -> int { v = 42; if c then v else 0 }\nmain() -> int = f(true);\n",
        ),
    ] {
        let (errs, warns) = check_dot_src(src)?;
        assert!(
            errs.is_empty() && warns.is_empty(),
            "[{label}] unexpected errs={errs:?} warns={warns:?}"
        );
    }

    // Fail-closed negative matrix (every required DotAssign, single_write, and warning code).
    let neg_cases: [(&str, &str, &str, bool); 10] = [
        (
            "retired_local",
            "main() -> int { local x = 1; x }\n",
            "E_RETIRED_LOCAL_BINDING",
            false,
        ),
        (
            "top_dot",
            ".C = 1;\nmain() -> int = 0;\n",
            "E_TOP_LEVEL_DOT_BINDING",
            false,
        ),
        (
            "leading_dot_expr",
            "main() -> int { x = 1; y = .x; y }\n",
            "E_LEADING_DOT_EXPR",
            false,
        ),
        (
            "unbound_dot",
            "main() -> int { { .x = 1; }; 0 }\n",
            "E_DOT_EXPOSED_UNBOUND_BLOCK",
            false,
        ),
        (
            "bare_with_exposed",
            "main() -> int { .x = 1; x }\n",
            "E_BLOCK_BARE_WITH_EXPOSED",
            false,
        ),
        (
            "branch_exposed_mismatch",
            "f(c: bool) = if c { .a = 1; .b = 2; } else { .a = 3; };\nmain() -> int = 0;\n",
            "E_BRANCH_EXPOSED_MISMATCH",
            false,
        ),
        (
            "one_arm_bare",
            "f(c: bool) -> int { if c { 42 }; 0 }\nmain() -> int = f(true);\n",
            "E_BRANCH_SHAPE_MISMATCH",
            false,
        ),
        (
            "dup_next_state",
            "f() -> int = loop i { initial x = 0; while i < 3; x' = x + 1; x' = x + 2; x };\nmain() -> int = f();\n",
            "E_DUPLICATE_NEXT_STATE_ASSIGN",
            false,
        ),
        (
            "unused_val",
            "main() -> int { dead = 1 + 2; 0 }\n",
            "W_UNUSED_VALUE",
            true,
        ),
        (
            "redundant_self_next",
            "f(c: bool) -> int = loop i { initial x = 0; while i < 3; if c { x' = x + 1; } else { x' = x; }; x };\nmain() -> int = f(true);\n",
            "W_REDUNDANT_SELF_NEXT_ASSIGN",
            true,
        ),
    ];
    for (label, src, want_code, is_warn) in neg_cases {
        let (errs, warns) = check_dot_src(src)?;
        let bag = if is_warn { &warns } else { &errs };
        assert!(
            bag.iter().any(|c| c == want_code),
            "[{label}] expected {want_code}, got errs={errs:?} warns={warns:?}"
        );
    }

    // Run live pure-Zed block_check + gen probe (expected = 1 + 2 + 4 = 7).
    let ws = StagedWs::new("block_gen_parity")?;
    let got = run_ws_probe(&ws, "block_gen_probe.zed", BLOCK_AND_GEN_PROBE)?;
    assert_eq!(got, "7", "pure-Zed block_check+gen probe mismatch");
    Ok(())
}

const INTRINSICS_AND_FACET_PROBE: &str = r#"//! Differential parity probe for `check.intrinsics.*` and `check.facet_wire.*` deltas.
import check.facet_wire.families.{facet_use_empty};
import check.facet_wire.shapes.{fmt_shape};
import check.intrinsics.{intrinsic_cryptosafe_allowed_on_tier};
import check.intrinsics.query_walk.{e_target_query_requires_equivalent, unquote_string_lit, walk_decl_target_queries};
import diag.model.{diag_error};
import domains.shapes.shape_type.{axis_unnamed, shape_new};
import domains.shapes.size_expr.{size_from_int};
import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};
import syntax.ast.{arena_alloc_decl, arena_alloc_expr, arena_new};
import syntax.ast.decl_annot.{Annot};
import syntax.ast.decl_item.{DeclFunction};
import syntax.ast.expr.{ExprAnnotated, ExprCall, ExprIf, ExprReadFacet};
import syntax.ast.expr_ops.{CallArg};
import syntax.ast.remap.{RemapBinder, RemapClause, RemapOutLevel};
import zir.intrinsics.{cpu_feat_dit_doit, cpu_feat_popcnt, cpu_feat_sse2};
import zir.intrinsics_tiers.{CpuTierSpec};

main() -> int {
  sp = span_synthetic();
  it0 = interner_new();
  (it1, s_target) = interner_intern(it0, "target");
  (it2, s_has) = interner_intern(it1, "has_intrinsic");
  (it3, s_pop) = interner_intern(it2, "\"bit.popcount\"");
  (it4, s_eqv) = interner_intern(it3, "equivalent");
  (it5, s_fn) = interner_intern(it4, "f");
  a0 = arena_new();
  (a1, e_tgt) = arena_alloc_expr(a0, #name(s_target), sp);
  (a2, e_rf) = arena_alloc_expr(a1, #readFacet(ExprReadFacet(receiver: e_tgt, facet: s_has)), sp);
  (a3, e_arg) = arena_alloc_expr(a2, #string(s_pop), sp);
  (a4, e_call) = arena_alloc_expr(a3, #call(ExprCall(callee: e_rf, args: [CallArg(label: #none, value: e_arg, span: sp)])), sp);
  (a5, e_hole) = arena_alloc_expr(a4, #hole, sp);
  (a6, e_rmp) = arena_alloc_expr(a5, #remap(RemapClause(source: e_hole, key_binders: [RemapBinder(name: #none, span: sp)], input_tupled: false, val_binder: RemapBinder(name: #none, span: sp), out_keys: [RemapOutLevel(label: #none, expr: e_call, span: sp)], output_tupled: false, val_label: #none, out_val: e_hole, reducer: #none)), sp);
  (a7, d_bad) = arena_alloc_decl(a6, #function(DeclFunction(is_local: false, name: s_fn, params: [], ret_ty: #none, body: e_rmp, tests: [])), sp);
  (a8, e_if) = arena_alloc_expr(a7, #if(ExprIf(cond: e_call, then_branch: e_hole, else_branch: e_hole)), sp);
  (a9, e_ann) = arena_alloc_expr(a8, #annotated(ExprAnnotated(annots: [Annot(name: s_eqv, args: [], has_parens: false, span: sp)], expr: e_if)), sp);
  (a10, d_ok) = arena_alloc_decl(a9, #function(DeclFunction(is_local: false, name: s_fn, params: [], ret_ty: #none, body: e_ann, tests: [])), sp);
  bad_ds = walk_decl_target_queries(a10, it5, d_bad, []);
  ok_ds = walk_decl_target_queries(a10, it5, d_ok, []);
  q_ok = bad_ds.len == 1 && (bad_ds[0] else #outOfBounds -> diag_error("", sp, "")).code.raw == e_target_query_requires_equivalent()
    && ok_ds.len == 0 && (unquote_string_lit("\"bit.popcount\"") else #none -> "") == "bit.popcount";
  b0 = if q_ok then 1 else 0;
  t_dit = CpuTierSpec(name: "v3_dit", arch: #x86_64, req_mask: bitOr(bitOr(cpu_feat_sse2(), cpu_feat_popcnt()), cpu_feat_dit_doit()), vector_width_bits: 128, ct_dit_active: true);
  t_nodit = CpuTierSpec(name: "v3_nodit", arch: #x86_64, req_mask: bitOr(cpu_feat_sse2(), cpu_feat_popcnt()), vector_width_bits: 128, ct_dit_active: false);
  dit_ok = intrinsic_cryptosafe_allowed_on_tier(t_dit, #bitPopcount, true)
    && !intrinsic_cryptosafe_allowed_on_tier(t_nodit, #bitPopcount, true)
    && intrinsic_cryptosafe_allowed_on_tier(t_nodit, #bitPopcount, false)
    && !intrinsic_cryptosafe_allowed_on_tier(t_dit, #mathSqrt, true)
    && intrinsic_cryptosafe_allowed_on_tier(t_dit, #mathSqrt, false);
  b1 = if dit_ok then 2 else 0;
  fu = facet_use_empty();
  sh_ok = !fu.order && match shape_new([axis_unnamed(size_from_int(3)), axis_unnamed(size_from_int(4))]) { #ok(sh) -> fmt_shape(sh) == "[3, 4]", #err(_) -> false };
  b2 = if sh_ok then 4 else 0;
  b0 + b1 + b2
}
"#;

#[test]
fn rust_vs_zed_intrinsics_and_facet_wire_parity() -> TestRes {
    // 1. Rust `intrinsics`: unguarded query rejected, `@equivalent` accepted, user `@intrinsic` rejected,
    //    `f32` vs `f64` signature rejected.
    let bad_q = "f() -> int = if target::has_intrinsic(\"bit.popcount\") { 1 } else { 0 };\n";
    let ok_q =
        "f() -> int = @equivalent if target::has_intrinsic(\"bit.popcount\") { 1 } else { 0 };\n";
    let user_intr = "@intrinsic(\"bit.popcount\") my_pop(x: int) -> int = x;\n";
    let bad_sig = "@intrinsic(\"math.sqrt\") my_sq(x: f32) -> f32 = x;\n";

    let run_intr = |src: &str, cfg: IntrinsicCheckConfig| -> Vec<String> {
        let mut it = Interner::new();
        let (p, r, t) =
            check_module_source_with_config(FileId(0), src, &mut it, CheckConfig::DOT_ASSIGN);
        check_unit_intrinsics(&p.arena, &p.top_decls, &r, &t, &it, cfg)
            .into_iter()
            .map(|d| d.code.0.to_owned())
            .collect()
    };
    let dflt = IntrinsicCheckConfig::default();
    let trusted = IntrinsicCheckConfig {
        allow_intrinsic_decls: true,
        trusted_prelude_start: None,
    };
    assert!(
        run_intr(bad_q, dflt)
            .iter()
            .any(|c| c == E_TARGET_QUERY_REQUIRES_EQUIVALENT)
    );
    assert!(run_intr(ok_q, dflt).is_empty());
    assert!(
        run_intr(user_intr, dflt)
            .iter()
            .any(|c| c == E_INTRINSIC_RESTRICTED)
    );
    assert!(
        run_intr(bad_sig, trusted)
            .iter()
            .any(|c| c == E_INTRINSIC_SIGNATURE_MISMATCH)
    );

    // 2. Rust `facet_wire`: `scan_facet_use` (`pure`/`cryptosafe`/`pmu_open`), executable `.to` +
    //    cross-unit comparison + `assumedUnits` + cached cross-arg shape unification.
    let pmu_src = "@pure f() -> int = pmu_open();\n";
    let mut it_p = Interner::new();
    let pp = parse_module_with_mode(FileId(0), pmu_src, &mut it_p, SyntaxMode::DotAssign);
    let fu = scan_facet_use(&pp.arena, &it_p);
    assert!(
        fu.order,
        "pure + pmu_open must trigger order/capability facet family"
    );

    let unit_exec = r#"
add_len(a: int with assumedUnits("m"), b: int with units("km")) -> bool {
  a < b
}
main() -> int {
  d = (2 with units("km")).to("m");
  ok = add_len(500, 1 with units("km"));
  if ok then (d without units("m")) else 0
}
"#;
    assert_4way_elf("facet_wire_units_exec", unit_exec, "2000")?;

    let bad_shapes = r#"
dot_m(a: [f64; n, m], b: [f64; m, k]) -> int = 0;
use_bad(x: [f64; 2, 3], y: [f64; 4, 5]) -> int = dot_m(x, y) + dot_m(x, y);
"#;
    let (errs, _) = check_dot_src(bad_shapes)?;
    assert!(
        errs.iter()
            .filter(|c| c.as_str() == "E_TENSOR_SHAPE_MISMATCH")
            .count()
            >= 2,
        "cached shape check must re-point and emit mismatch at every repeated call: {errs:?}"
    );

    // 3. Run live pure-Zed intrinsics + facet_wire probe (expected = 1 + 2 + 4 = 7).
    let ws = StagedWs::new("intr_facet_parity")?;
    let got = run_ws_probe(&ws, "intr_facet_probe.zed", INTRINSICS_AND_FACET_PROBE)?;
    assert_eq!(got, "7", "pure-Zed intrinsics+facet_wire probe mismatch");
    Ok(())
}

const FOUR_WAY_COMBINED_PROBE: &str = r#"//! Lean 4-way standalone AOT probe exercising all 5 synced `check_b` subsystems together.
import check.block_check.sinks.{is_builtin_void_sink_name, is_builtin_write_sink_name};
import check.block_check.types.{block_table_new};
import check.elab.lower_coll_corpus.{plan_coll_prim};
import check.elab.lower_ports.{OP_PMU_OPEN, is_port_prelude_name, port_prelude_domain};
import check.elab.lower_r7_wire.{grammar_op_is_binary, store_op_kind_code};
import check.elab.reduce_par_lower.{carrier_for_combiner, policy_code_for_carrier};
import check.elab.reduce_plan.{par_fold_combiner_flag_op};
import check.facet_wire.families.{facet_use_empty};
import check.gen.single_write.lattice.{next_write_state};
import check.intrinsics.query_walk.{unquote_string_lit};
import intern.interner.{SymId};
import span.types.{span_synthetic};

main() -> int {
  sp = span_synthetic();
  c1 = if is_port_prelude_name("pmu_open") && OP_PMU_OPEN == 90 then 1 else 0;
  c2 = if (port_prelude_domain("readBytes") else #none -> "") == "fs" then 2 else 0;
  c3 = if par_fold_combiner_flag_op(#add) == 1 && (carrier_for_combiner(#f64, #add) else #none -> -1) == 2 && (policy_code_for_carrier(#compensated, 2, #add) else #none -> -1) == 1 then 4 else 0;
  c4 = if match plan_coll_prim(#arrayPush) { #simple(#arrayPush, false) -> true, _ -> false } && store_op_kind_code(#storeCommit) == 6 && grammar_op_is_binary(#parseBytes) then 8 else 0;
  c5 = if is_builtin_void_sink_name("flush") && !is_builtin_void_sink_name("writeFile") && is_builtin_write_sink_name("writeFile") && !block_table_new().in_interface_law then 16 else 0;
  sx = SymId(raw: 1);
  c6 = match next_write_state(#none, sx, sp, #none, #sequential) { #none -> 0, (st1, _) -> match next_write_state(st1, sx, sp, #none, #sequential) { #none -> 0, (_, w2) -> if w2 is not #none then 32 else 0 } };
  c7 = if (unquote_string_lit("\"bit.popcount\"") else #none -> "") == "bit.popcount" && !facet_use_empty().order then 64 else 0;
  c1 + c2 + c3 + c4 + c5 + c6 + c7
}
"#;

#[test]
fn four_way_differential_stripped_aot_elf_check_b() -> TestRes {
    let ws = StagedWs::new("four_way")?;
    let entry = ws.write_entry("four_way_check_b.zed", FOUR_WAY_COMBINED_PROBE)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    assert_4way_elf("selfhost_check_b_combined", &linked, "127")
}
