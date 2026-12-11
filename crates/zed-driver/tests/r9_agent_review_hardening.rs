#![forbid(unsafe_code)]
//! Comprehensive verification and 4-way differential parity suite for pure-Zed
//! verification hardening (`R9-02c/verification-hardening`) and the agent/reviewer
//! CLI core (`R9-04c/agent-review-surface`) under `zed/tooling/agent_review/`:
//! 1. File hygiene (`<= 500` LOC, `<= 110` cols, `PortCaps = []`, 0-warning `DotAssign`
//!    workspace check, byte-identical idempotent `format_source_canonical_with_mode`,
//!    AST structural equality, and zero-error `ZedDoc` link/section verification).
//! 2. Token-budgeted BFS context packing (`context_pack.zed`) + offline `$O(1)`
//!    diagnostic catalog (`explain_catalog.zed`).
//! 3. Compiler-extracted module spec renderer, semantic `capability_escalation` diff,
//!    `--dry-run` effect-plan preview, and `relate_runs` schedule/secret/grant
//!    invariance checks (`spec_and_diff.zed`).
//! 4. Typed `?hole` goal extractor & fail-closed `build`/`cert` refusal (`typed_holes.zed`).
//! 5. Proof-vs-binary check reconciliation (`E_CLAIMED_CHECK_MISSING` &
//!    `W_UNACCOUNTED_CHECK`) + `--distrust` boundary generator (`proof_reconcile.zed`).
//! 6. `@ensure`/`@invariant` precondition vacuity prober (`x > 10 && x < 5`),
//!    `--hostile` randomness paradox (`universal: false` vs `true`), and `--fault-all`
//!    exhaustive `$2^k$` / budgeted multi-fault branching (`vacuity_hostile.zed`).
//! 7. Unified `@realtime` / `@bounded` call-graph verifier (`realtime_check.zed`).
//! 8. Tamper-evident keyed BLAKE3 Merkle-chained `ZEDRLOG3` replay evidence writer,
//!    official BLAKE3 vector parity, and exact single-bit tamper index detection
//!    (`merkle_replay.zed`, `b3_compress.zed`).
//! 9. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols,
//!    `live_objects() == 0`) across all 7 modules.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode,
    compile_workspace_file, extract_doc_workspace, format_doc_issue, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    validate_workspace_links_and_sections, verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_resolve::parse_manifest;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    SyntaxMode, check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const AGENT_REVIEW_FILES: [&str; 13] = [
    "zed/tooling/agent_review/b3_compress.zed",
    "zed/tooling/agent_review/codec.zed",
    "zed/tooling/agent_review/context_pack.zed",
    "zed/tooling/agent_review/distrust_gen.zed",
    "zed/tooling/agent_review/explain_catalog.zed",
    "zed/tooling/agent_review/interval_probe.zed",
    "zed/tooling/agent_review/merkle_replay.zed",
    "zed/tooling/agent_review/proof_reconcile.zed",
    "zed/tooling/agent_review/realtime_check.zed",
    "zed/tooling/agent_review/sort_util.zed",
    "zed/tooling/agent_review/spec_and_diff.zed",
    "zed/tooling/agent_review/typed_holes.zed",
    "zed/tooling/agent_review/vacuity_hostile.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_agent_review_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_with_driver(label: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let pkg_dir = repo_root().join("zed/tooling/agent_review");
    fs::copy(
        pkg_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for rel in AGENT_REVIEW_FILES {
        let src_path = repo_root().join(rel);
        let fname = src_path
            .file_name()
            .ok_or_else(|| format!("missing filename for {rel}"))?;
        fs::copy(&src_path, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_driver_entry.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_dot_unit(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?)
}

fn call_jit_val(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    args: &[&str],
) -> Result<Value, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
    let mut ctx = RtContext::default();
    let mut owned_args = Vec::with_capacity(args.len());
    for s in args {
        owned_args.push(ctx.heap.alloc_rope_str_owned(s)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    for a in owned_args {
        ctx.heap.release(a).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
    Ok(val)
}

fn call_jit_str(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    args: &[&str],
) -> Result<String, Box<dyn Error>> {
    let val = call_jit_val(unit, jit, fn_name, args)?;
    match &val {
        Value::Str(s) => Ok(s.clone()),
        other => Err(format!("[{fn_name}] expected Utf8String, got {other:?}").into()),
    }
}

fn call_jit_int(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    args: &[&str],
) -> Result<i64, Box<dyn Error>> {
    let val = call_jit_val(unit, jit, fn_name, args)?;
    match &val {
        Value::Int(n) => Ok(n.to_i64().ok_or("int out of i64 range")?),
        other => Err(format!("[{fn_name}] expected int, got {other:?}").into()),
    }
}

fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected host RPATH/RUNPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

fn assert_4way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] 4-way output mismatch");
    assert!(
        rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] check_execs={} aot_bytes={}",
        rep.max_check_executions,
        rep.aot_size_bytes
    );
    let unit = compile_dot_unit(tag, src)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected, "[{tag}] run_jit mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] run_jit leaked RC objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf_strict(tag, &fs::read(&built.binary.path)?)
}

#[test]
fn agent_review_hygiene_manifest_canon_fmt_and_doc_links() -> TestRes {
    let manifest_src =
        fs::read_to_string(repo_root().join("zed/tooling/agent_review/zed.manifest"))?;
    let manifest = parse_manifest(FileId(0), &manifest_src)
        .map_err(|e| format!("manifest parse failed: {e:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "agent_review/zed.manifest must maintain PortCaps = []"
    );

    let mut fmt_drifts = Vec::new();
    for (idx, rel) in AGENT_REVIEW_FILES.iter().enumerate() {
        let abs = repo_root().join(rel);
        let src = fs::read_to_string(&abs)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        for (ln, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", ln + 1);
        }

        let fid = FileId(idx as u32);
        let fmt1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel} format1 failed: {e:?}"))?;
        if src != fmt1.formatted {
            let mut detail = format!("--- {rel} ---\n");
            let a_lines: Vec<&str> = src.lines().collect();
            let b_lines: Vec<&str> = fmt1.formatted.lines().collect();
            let max_l = a_lines.len().max(b_lines.len());
            for i in 0..max_l {
                let al = a_lines.get(i).copied().unwrap_or("<EOF>");
                let bl = b_lines.get(i).copied().unwrap_or("<EOF>");
                if al != bl {
                    detail.push_str(&format!("  L{}: - {al}\n  L{}: + {bl}\n", i + 1, i + 1));
                }
            }
            fmt_drifts.push(detail);
        }
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel} format2 failed: {e:?}"))?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "{rel} format not idempotent"
        );

        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse1: {:?}", p1.errors);
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
        assert!(p2.errors.is_empty(), "{rel} parse2: {:?}", p2.errors);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("{rel} AST mismatch after fmt: {e}"))?;

        let cw = compile_workspace_file(&abs, dot_pkg_cfg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} check errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    assert!(
        fmt_drifts.is_empty(),
        "DotAssign canonical format drift in {} file(s):\n{}",
        fmt_drifts.len(),
        fmt_drifts.join("\n")
    );

    let doc_ws = extract_doc_workspace(
        &repo_root().join("zed/tooling/agent_review"),
        DocSiteConfig {
            syntax_mode: SyntaxMode::DotAssign,
            document_private: true,
            strict_links: true,
        },
    )?;
    assert_eq!(doc_ws.modules.len(), AGENT_REVIEW_FILES.len());
    let (links_checked, issues) = validate_workspace_links_and_sections(&doc_ws);
    assert!(
        links_checked >= 500,
        "expected rich doc cross-links, got {links_checked}"
    );
    assert!(
        issues.is_empty(),
        "unresolved ZedDoc links/sections:\n{}",
        issues
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    Ok(())
}

#[test]
fn context_pack_bfs_budget_truncation_and_4way_parity() -> TestRes {
    let driver = r##"
import context_pack.{ContextGraph, ContextNode, pack_context, pack_context_json, pack_context_markdown};
mk_demo_graph() -> ContextGraph = ContextGraph(nodes: [
  ContextNode(id: 0, name: "app.entry", signature: "(x: int) -> int", effects: ["readsExternal"],
    capabilities: ["clock"], contracts: ["@ensure(result >= 0)"], token_cost: 10, imports: [1, 2]),
  ContextNode(id: 1, name: "app.left", signature: "(a: int) -> int",
    effects: ["writesExternal", "idempotentWrite"], capabilities: ["fs.write", "fs.read"],
    contracts: ["@invariant(a >= 0)"], token_cost: 10, imports: [3]),
  ContextNode(id: 2, name: "app.right", signature: "(b: int) -> int", effects: [],
    capabilities: [], contracts: ["@ensure(b <= 100)"], token_cost: 12, imports: [3]),
  ContextNode(id: 3, name: "app.shared", signature: "(k: int) -> bool", effects: [],
    capabilities: [], contracts: [], token_cost: 10, imports: [0, 4]),
  ContextNode(id: 4, name: "app.tail", signature: "() -> int", effects: [], capabilities: [],
    contracts: [], token_cost: 0, imports: []),
]);
probe_full_json() -> Utf8String = pack_context_json(mk_demo_graph(), 0, 200);
probe_trunc_json() -> Utf8String = pack_context_json(mk_demo_graph(), 0, 25);
probe_trunc_md() -> Utf8String = pack_context_markdown(mk_demo_graph(), 0, 25);
main() -> int {
  g = mk_demo_graph();
  full = pack_context(g, 0, 200);
  trunc = pack_context(g, 0, 25);
  tiny = pack_context(g, 0, 5);
  oob = pack_context(g, 99, 100);
  neg = pack_context(g, 0, -4);
  ok_full = !full.truncated && full.included_ids.len == 5 && full.omitted_ids.len == 0
    && full.tokens_used <= 200;
  ok_trunc = trunc.truncated && trunc.included_ids.len == 2 && trunc.tokens_used == 20
    && trunc.tokens_used <= 25 && trunc.omitted_ids.len == 2;
  ok_tiny = tiny.truncated && tiny.included_ids.len == 0 && tiny.tokens_used == 0
    && tiny.omitted_ids.len == 1;
  ok_oob = !oob.truncated && oob.included_ids.len == 0 && oob.tokens_used == 0;
  ok_neg = neg.truncated && neg.max_tokens == 0 && neg.tokens_used == 0;
  if ok_full && ok_trunc && ok_tiny && ok_oob && ok_neg then 101 else 0
}
"##;
    let src = link_with_driver("ctx_pack", driver)?;
    let unit = compile_dot_unit("ctx_pack_test", &src)?;
    let jit = compile_jit(&unit)?;

    let full_js = call_jit_str(&unit, &jit, "probe_full_json", &[])?;
    assert!(full_js.contains(r#""schema":"zed.context.v1""#));
    assert!(full_js.contains(r#""truncated":false"#));
    assert!(full_js.contains(r#""included_ids":[0,1,2,3,4]"#));
    assert!(full_js.contains(r#""capabilities":["fs.read","fs.write"]"#));
    assert!(full_js.contains(r#""contracts":["@ensure(result >= 0)"]"#));

    let trunc_js = call_jit_str(&unit, &jit, "probe_trunc_json", &[])?;
    assert!(trunc_js.contains(r#""truncated":true"#));
    assert!(trunc_js.contains(r#""tokens_used":20"#));
    assert!(trunc_js.contains(r#""included_ids":[0,1]"#));
    assert!(trunc_js.contains(r#""omitted_ids":[2,3]"#));

    let trunc_md = call_jit_str(&unit, &jit, "probe_trunc_md", &[])?;
    assert!(trunc_md.contains("# Zed Context Pack"));
    assert!(trunc_md.contains("### app.entry (depth 0, 10 tokens)"));
    assert!(trunc_md.contains("### app.left (depth 1, 10 tokens)"));
    assert!(!trunc_md.contains("### app.right"));

    assert_4way_and_elf("context_pack_4way", &src, "int:101")
}

#[test]
fn explain_catalog_o1_all_codes_unknown_and_4way_parity() -> TestRes {
    let driver = r##"
import explain_catalog.{explain_all_codes_json, explain_catalog_count, explain_code_id_o1, explain_code_json};
probe_id(code: Utf8String) -> int = explain_code_id_o1(code);
probe_json(code: Utf8String) -> Utf8String = explain_code_json(code);
probe_all() -> Utf8String = explain_all_codes_json();
main() -> int {
  c1 = explain_code_id_o1("E_CAPABILITY_DENIED");
  c2 = explain_code_id_o1("E_NON_IDEMPOTENT_RETRY");
  c3 = explain_code_id_o1("E_CONCURRENT_EXTERNAL_EFFECT");
  c4 = explain_code_id_o1("E_VACUOUS_PRECONDITION");
  c5 = explain_code_id_o1("E_HOLE_REMAINING");
  c6 = explain_code_id_o1("E_REALTIME_VIOLATION");
  c7 = explain_code_id_o1("E_CLAIMED_CHECK_MISSING");
  c8 = explain_code_id_o1("W_UNACCOUNTED_CHECK");
  c9 = explain_code_id_o1("E_CAPABILITY_ESCALATION");
  c10 = explain_code_id_o1("E_REPLAY_CHAIN_TAMPERED");
  c_unk = explain_code_id_o1("E_DOES_NOT_EXIST");
  c_emp = explain_code_id_o1("");
  if c1 == 1 && c2 == 2 && c3 == 3 && c4 == 4 && c5 == 5 && c6 == 6 && c7 == 7 && c8 == 8
    && c9 == 9 && c10 == 10 && c_unk == 0 && c_emp == 0 && explain_catalog_count() == 16
  then 102 else 0
}
"##;
    let src = link_with_driver("explain_cat", driver)?;
    let unit = compile_dot_unit("explain_cat_test", &src)?;
    let jit = compile_jit(&unit)?;

    let codes = [
        (1, "E_CAPABILITY_DENIED", "capabilities"),
        (2, "E_NON_IDEMPOTENT_RETRY", "effects"),
        (3, "E_CONCURRENT_EXTERNAL_EFFECT", "effects"),
        (4, "E_VACUOUS_PRECONDITION", "verification"),
        (5, "E_HOLE_REMAINING", "holes"),
        (6, "E_REALTIME_VIOLATION", "realtime"),
        (7, "E_CLAIMED_CHECK_MISSING", "verification"),
        (8, "W_UNACCOUNTED_CHECK", "verification"),
        (9, "E_CAPABILITY_ESCALATION", "authority"),
        (10, "E_REPLAY_CHAIN_TAMPERED", "replay"),
        (11, "E_HOSTILE_PROFILE_FAILURE", "testing"),
        (12, "E_FAULT_BRANCH_UNHANDLED", "testing"),
        (13, "E_UNHANDLED_FAILURE", "types"),
        (14, "E_NON_EXHAUSTIVE_MATCH", "types"),
        (15, "E_DOT_EXPOSED_UNBOUND_BLOCK", "syntax"),
        (16, "E_DUPLICATE_NEXT_STATE_ASSIGN", "generations"),
    ];
    let all_js = call_jit_str(&unit, &jit, "probe_all", &[])?;
    for (id, code, cat) in codes {
        assert_eq!(
            call_jit_int(&unit, &jit, "probe_id", &[code])?,
            id,
            "{code}"
        );
        let js = call_jit_str(&unit, &jit, "probe_json", &[code])?;
        assert!(js.contains(r#""found":true"#), "{code}: {js}");
        assert!(js.contains(&format!(r#""code":"{code}""#)));
        assert!(js.contains(&format!(r#""category":"{cat}""#)));
        assert!(js.contains(r#""summary":""#));
        assert!(js.contains(r#""rationale":""#));
        assert!(js.contains(r#""fix_plan":""#));
        assert!(js.contains(r#""spec_ref":"design/"#));
        assert!(all_js.contains(code));
    }

    let unk = call_jit_str(&unit, &jit, "probe_json", &["E_UNKNOWN_CODE_XYZ"])?;
    assert!(unk.contains(r#""found":false"#));
    assert!(unk.contains(r#""error":"E_UNKNOWN_DIAG_CODE""#));

    assert_4way_and_elf("explain_catalog_4way", &src, "int:102")
}

#[test]
fn spec_and_diff_authority_escalation_dry_run_relate_runs_and_4way_parity() -> TestRes {
    let driver = r##"
import spec_and_diff.{
  DryRunStep,
  FnSpec,
  ModuleSpec,
  RunObservation,
  diff_authority,
  relate_runs,
  render_dry_run_plan_json,
  render_module_spec_json,
};
mk_old_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.0", functions: [
  FnSpec(name: "read_balance", signature: "(id: int) -> int", capabilities: ["fs.read", "fs.write"],
    effects: ["readsExternal"], contracts: ["@ensure(result >= 0)"], foreign_calls: [],
    assumptions: [], bug_markers: [], idempotent_write: true),
]);
mk_escalated_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.1.0", functions: [
  FnSpec(name: "read_balance", signature: "(id: int) -> int",
    capabilities: ["fs.read", "fs.write", "net.send"], effects: ["readsExternal", "writesExternal"],
    contracts: ["@ensure(result >= 0)"], foreign_calls: ["libc.send"],
    assumptions: ["assume_non_null"], bug_markers: ["#bug:legacy_parse"], idempotent_write: false),
]);
mk_renamed_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.1", functions: [
  FnSpec(name: "fetch_balance_v2", signature: "(id: int) -> int", capabilities: ["fs.write", "fs.read"],
    effects: ["readsExternal"], contracts: ["@ensure(result >= 0)"], foreign_calls: [],
    assumptions: [], bug_markers: [], idempotent_write: true),
]);
mk_narrowed_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.2", functions: [
  FnSpec(name: "read_balance", signature: "(id: int) -> int", capabilities: ["fs.read"],
    effects: ["readsExternal"], contracts: ["@ensure(result >= 0)"], foreign_calls: [],
    assumptions: [], bug_markers: [], idempotent_write: true),
]);
probe_spec_json() -> Utf8String = render_module_spec_json(mk_old_spec());
probe_esc_json() -> Utf8String = diff_authority(mk_old_spec(), mk_escalated_spec()).json;
probe_ren_json() -> Utf8String = diff_authority(mk_old_spec(), mk_renamed_spec()).json;
probe_nar_json() -> Utf8String = diff_authority(mk_old_spec(), mk_narrowed_spec()).json;
probe_dry_json() -> Utf8String = render_dry_run_plan_json([
  DryRunStep(seq: 0, capability: "fs.write", target: "/var/ledger.bin", writes_external: true,
    idempotent: false, detail: "append"),
]);
main() -> int {
  old_s = mk_old_spec();
  esc = diff_authority(old_s, mk_escalated_spec());
  ren = diff_authority(old_s, mk_renamed_spec());
  nar = diff_authority(old_s, mk_narrowed_spec());
  s0 = [DryRunStep(seq: 0, capability: "fs.read", target: "a", writes_external: false,
    idempotent: true, detail: "get")];
  s1 = [DryRunStep(seq: 0, capability: "fs.write", target: "b", writes_external: true,
    idempotent: true, detail: "put")];
  r_a = RunObservation(run_label: "r1", schedule_id: 1, secret_tag: 10, grants: ["fs.read"],
    output_digest: "deadbeef", effect_plan: s0);
  r_same = RunObservation(run_label: "r2", schedule_id: 2, secret_tag: 20,
    grants: ["fs.read", "clock"], output_digest: "deadbeef", effect_plan: s0);
  r_secret = RunObservation(run_label: "r3", schedule_id: 1, secret_tag: 99, grants: ["fs.read"],
    output_digest: "cafebabe", effect_plan: s0);
  r_sched = RunObservation(run_label: "r4", schedule_id: 7, secret_tag: 10, grants: ["fs.read"],
    output_digest: "deadbeef", effect_plan: s1);
  r_grant = RunObservation(run_label: "r5", schedule_id: 1, secret_tag: 10,
    grants: ["fs.read", "net.send"], output_digest: "00112233", effect_plan: s0);
  rel_ok = relate_runs(r_a, r_same);
  rel_sec = relate_runs(r_a, r_secret);
  rel_sch = relate_runs(r_a, r_sched);
  rel_gr = relate_runs(r_a, r_grant);
  ok1 = esc.capability_escalation && esc.widened_capabilities.len == 1
    && esc.widened_effects.len == 1 && esc.added_foreign.len == 1
    && esc.added_assume.len == 1 && esc.added_bug.len == 1;
  ok2 = !ren.capability_escalation && ren.renamed_only && !nar.capability_escalation
    && nar.narrowed_capabilities.len == 1;
  ok3 = rel_ok.schedule_invariant && rel_ok.secret_invariant && rel_ok.grant_invariant
    && !rel_sec.secret_invariant && !rel_sch.schedule_invariant && !rel_gr.grant_invariant;
  if ok1 && ok2 && ok3 then 103 else 0
}
"##;
    let src = link_with_driver("spec_diff", driver)?;
    let unit = compile_dot_unit("spec_diff_test", &src)?;
    let jit = compile_jit(&unit)?;

    let spec_js = call_jit_str(&unit, &jit, "probe_spec_json", &[])?;
    assert!(spec_js.contains(r#""schema":"zed.spec.v1""#));
    assert!(spec_js.contains(r#""capabilities":["fs.read","fs.write"]"#));

    let esc_js = call_jit_str(&unit, &jit, "probe_esc_json", &[])?;
    assert!(esc_js.contains(r#""capability_escalation":true"#));
    assert!(esc_js.contains(r#""widened_capabilities":["net.send"]"#));
    assert!(esc_js.contains(r#""added_foreign":["libc.send"]"#));
    assert!(esc_js.contains(r#""added_assume":["assume_non_null"]"#));
    assert!(esc_js.contains(r##""added_bug":["#bug:legacy_parse"]"##));

    let ren_js = call_jit_str(&unit, &jit, "probe_ren_json", &[])?;
    assert!(ren_js.contains(r#""capability_escalation":false"#));
    assert!(ren_js.contains(r#""renamed_only":true"#));

    let nar_js = call_jit_str(&unit, &jit, "probe_nar_json", &[])?;
    assert!(nar_js.contains(r#""capability_escalation":false"#));
    assert!(nar_js.contains(r#""narrowed_capabilities":["fs.write"]"#));

    let dry_js = call_jit_str(&unit, &jit, "probe_dry_json", &[])?;
    assert!(dry_js.contains(r#""has_external_writes":true"#));
    assert!(dry_js.contains(r#""all_writes_idempotent":false"#));

    assert_4way_and_elf("spec_and_diff_4way", &src, "int:103")
}

#[test]
fn typed_holes_goal_extraction_build_cert_refusal_and_4way_parity() -> TestRes {
    let driver = r##"
import typed_holes.{HoleGoal, ScopeBinding, collect_hole_goals_json, reject_holes_for_build};
mk_holes() -> [HoleGoal] = [
  HoleGoal(hole_id: "?step_b", file: "src/b.zed", start_byte: 120, end_byte: 127,
    expected_type: "int[0..=255]", refined_interval: "[0, 255]",
    in_scope_bindings: [ScopeBinding(name: "z", ty: "bool"), ScopeBinding(name: "a", ty: "int[0..=15]")],
    allowed_effects: ["readsExternal", "pure"]),
  HoleGoal(hole_id: "?step_a", file: "src/a.zed", start_byte: 10, end_byte: 17,
    expected_type: "Utf8String", refined_interval: "none",
    in_scope_bindings: [ScopeBinding(name: "msg", ty: "Utf8String")], allowed_effects: []),
];
probe_goals_json() -> Utf8String = collect_hole_goals_json(mk_holes());
probe_reject_holes() -> Utf8String = reject_holes_for_build(mk_holes(), "build").json;
probe_allow_empty_holes() -> Utf8String = reject_holes_for_build([], "cert").json;
main() -> int {
  hs = mk_holes();
  g_build = reject_holes_for_build(hs, "build");
  g_cert = reject_holes_for_build(hs, "cert");
  g_clean = reject_holes_for_build([], "cert");
  ok = !g_build.allowed && g_build.hole_count == 2 && !g_cert.allowed && g_clean.allowed
    && g_clean.hole_count == 0;
  if ok then 104 else 0
}
"##;
    let src = link_with_driver("typed_holes", driver)?;
    let unit = compile_dot_unit("typed_holes_test", &src)?;
    let jit = compile_jit(&unit)?;

    let goals_js = call_jit_str(&unit, &jit, "probe_goals_json", &[])?;
    assert!(goals_js.contains(r#""schema":"zed.holes.v1""#));
    assert!(goals_js.contains(r#""hole_count":2"#));
    let pos_a = goals_js.find("?step_a").ok_or("missing ?step_a")?;
    let pos_b = goals_js.find("?step_b").ok_or("missing ?step_b")?;
    assert!(pos_a < pos_b, "holes must be sorted canonically");
    assert!(goals_js.contains(r#""expected_type":"int[0..=255]""#));
    assert!(goals_js.contains(r#""refined_interval":"[0, 255]""#));
    assert!(goals_js.contains(
        r#""in_scope_bindings":[{"name":"a","type":"int[0..=15]"},{"name":"z","type":"bool"}]"#
    ));
    assert!(goals_js.contains(r#""allowed_effects":["pure","readsExternal"]"#));

    let refused = call_jit_str(&unit, &jit, "probe_reject_holes", &[])?;
    assert!(refused.contains(r#""allowed":false"#));
    assert!(refused.contains(r#""error_code":"E_HOLE_REMAINING""#));
    assert!(refused.contains(r#""blocking_ids":["?step_a","?step_b"]"#));

    let allowed = call_jit_str(&unit, &jit, "probe_allow_empty_holes", &[])?;
    assert!(allowed.contains(r#""allowed":true"#));
    assert!(allowed.contains(r#""error_code":"""#));

    assert_4way_and_elf("typed_holes_4way", &src, "int:104")
}

#[test]
fn proof_reconcile_mismatch_distrust_gen_and_4way_parity() -> TestRes {
    let driver = r##"
import proof_reconcile.{
  CheckObligation,
  EmittedCheck,
  ParamDomainSpec,
  generate_distrust_inputs_json,
  reconcile_proof_checks,
};
probe_mismatch_json() -> Utf8String {
  obs = [
    CheckObligation(site_id: 30, fn_name: "f_unproved_missing", kind: "div_zero",
      claimed_elided: false, has_verified_proof: false),
    CheckObligation(site_id: 10, fn_name: "f_proved_ok", kind: "bounds",
      claimed_elided: true, has_verified_proof: true),
    CheckObligation(site_id: 20, fn_name: "f_fake_proof", kind: "bounds",
      claimed_elided: true, has_verified_proof: false),
    CheckObligation(site_id: 40, fn_name: "f_redundant", kind: "overflow",
      claimed_elided: true, has_verified_proof: true),
  ];
  ems = [
    EmittedCheck(site_id: 50, fn_name: "f_orphan", kind: "bounds", trap_opcode: "ud2"),
    EmittedCheck(site_id: 40, fn_name: "f_redundant", kind: "overflow", trap_opcode: "ud2"),
  ];
  reconcile_proof_checks(obs, ems).json
}
probe_distrust_json() -> Utf8String = generate_distrust_inputs_json("safe_index_and_ratio", [
  ParamDomainSpec(name: "idx", domain_kind: 0, lo: 0, hi: 15, max_len: 0, union_variants: []),
  ParamDomainSpec(name: "x", domain_kind: 1, lo: 0, hi: 0, max_len: 0, union_variants: []),
  ParamDomainSpec(name: "xs", domain_kind: 2, lo: -5, hi: 5, max_len: 8, union_variants: []),
  ParamDomainSpec(name: "res", domain_kind: 3, lo: 0, hi: 0, max_len: 0,
    union_variants: ["#ok", "#customErr"]),
]);
main() -> int {
  clean = reconcile_proof_checks(
    [
      CheckObligation(site_id: 2, fn_name: "g", kind: "div_zero", claimed_elided: false,
        has_verified_proof: false),
      CheckObligation(site_id: 1, fn_name: "f", kind: "bounds", claimed_elided: true,
        has_verified_proof: true),
    ],
    [EmittedCheck(site_id: 2, fn_name: "g", kind: "div_zero", trap_opcode: "ud2")],
  );
  bad = reconcile_proof_checks(
    [CheckObligation(site_id: 1, fn_name: "fake", kind: "bounds", claimed_elided: true,
      has_verified_proof: false)],
    [EmittedCheck(site_id: 9, fn_name: "orphan", kind: "bounds", trap_opcode: "brk#1")],
  );
  ok_clean = clean.ok && clean.proved_elisions == 1 && clean.emitted_verified == 1
    && clean.missing_check_errors == 0 && clean.unaccounted_warnings == 0;
  ok_bad = !bad.ok && bad.missing_check_errors == 1 && bad.unaccounted_warnings == 1;
  if ok_clean && ok_bad then 105 else 0
}
"##;
    let src = link_with_driver("proof_reconcile", driver)?;
    let unit = compile_dot_unit("proof_reconcile_test", &src)?;
    let jit = compile_jit(&unit)?;

    let mm = call_jit_str(&unit, &jit, "probe_mismatch_json", &[])?;
    assert!(mm.contains(r#""ok":false"#));
    assert!(mm.contains(r#""proved_elisions":1"#));
    assert!(mm.contains(r#""missing_check_errors":2"#));
    assert!(mm.contains(r#""unaccounted_warnings":2"#));
    assert!(mm.contains(r#""code":"E_CLAIMED_CHECK_MISSING""#));
    assert!(mm.contains(r#""code":"W_UNACCOUNTED_CHECK""#));

    let dj = call_jit_str(&unit, &jit, "probe_distrust_json", &[])?;
    assert!(dj.contains(r#""schema":"zed.distrust.v1""#));
    assert!(dj.contains(r#""kind":"int""#));
    assert!(dj.contains(r#""kind":"float""#));
    assert!(dj.contains(r#""NaN""#));
    assert!(dj.contains(r#""kind":"slice""#));
    assert!(dj.contains(r#""kind":"union""#));
    assert!(dj.contains(r##""#customErr""##));

    assert_4way_and_elf("proof_reconcile_4way", &src, "int:105")
}

#[test]
fn vacuity_hostile_fault_all_and_4way_parity() -> TestRes {
    let driver = r##"
import interval_probe.{DomainRange, IntervalAtom};
import vacuity_hostile.{
  FaultSite,
  PreconditionSpec,
  build_hostile_profile_outcomes,
  evaluate_hostile_profiles,
  explore_fault_all,
  probe_precondition_vacuity,
};
probe_vacuous_json() -> Utf8String = probe_precondition_vacuity(PreconditionSpec(
  contract_name: "bad_ensure_contradiction", num_vars: 1, var_domains: [],
  atoms: [IntervalAtom(var_id: 0, op: 1, bound: 10), IntervalAtom(var_id: 0, op: 3, bound: 5)],
)).json;
probe_hostile_paradox_json() -> Utf8String = evaluate_hostile_profiles(
  "stub_rng_caller", build_hostile_profile_outcomes(false, true, true, true),
).json;
probe_fault_all_json() -> Utf8String = explore_fault_all([
  FaultSite(site_id: 0, label: "read_cfg", atoms: ["#ok", "#ioError"]),
  FaultSite(site_id: 1, label: "fetch_api", atoms: ["#ok", "#timeout"]),
  FaultSite(site_id: 2, label: "lookup_db", atoms: ["#ok", "#notFound"]),
], 32).json;
main() -> int {
  v_bad = probe_precondition_vacuity(PreconditionSpec(contract_name: "c_bad", num_vars: 1,
    var_domains: [],
    atoms: [IntervalAtom(var_id: 0, op: 1, bound: 10), IntervalAtom(var_id: 0, op: 3, bound: 5)]));
  v_disj = probe_precondition_vacuity(PreconditionSpec(contract_name: "c_disj", num_vars: 1,
    var_domains: [[DomainRange(lo: 0, hi: 3), DomainRange(lo: 10, hi: 12)]],
    atoms: [IntervalAtom(var_id: 0, op: 1, bound: 3), IntervalAtom(var_id: 0, op: 3, bound: 10)]));
  v_sat = probe_precondition_vacuity(PreconditionSpec(contract_name: "c_ok", num_vars: 1,
    var_domains: [], atoms: [
      IntervalAtom(var_id: 0, op: 0, bound: 2),
      IntervalAtom(var_id: 0, op: 2, bound: 10),
      IntervalAtom(var_id: 0, op: 5, bound: 2),
    ]));
  h_univ = evaluate_hostile_profiles("pure_fn", build_hostile_profile_outcomes(true, true, true, true));
  h_stub = evaluate_hostile_profiles("stub_rng", build_hostile_profile_outcomes(false, true, true, true));
  f_full = explore_fault_all([
    FaultSite(site_id: 0, label: "s0", atoms: ["#ok", "#ioError"]),
    FaultSite(site_id: 1, label: "s1", atoms: ["#ok", "#timeout"]),
    FaultSite(site_id: 2, label: "s2", atoms: ["#ok", "#notFound"]),
  ], 32);
  f_cap = explore_fault_all([
    FaultSite(site_id: 0, label: "s0", atoms: ["#ok", "#ioError"]),
    FaultSite(site_id: 1, label: "s1", atoms: ["#ok", "#ioError"]),
    FaultSite(site_id: 2, label: "s2", atoms: ["#ok", "#ioError"]),
    FaultSite(site_id: 3, label: "s3", atoms: ["#ok", "#ioError"]),
  ], 6);
  f_empty = explore_fault_all([], 8);
  ok_v = v_bad.vacuous && v_bad.unsat_var == 0 && v_disj.vacuous && !v_sat.vacuous
    && (v_sat.witness[0] else #outOfBounds -> -1) == 3;
  ok_h = h_univ.universal && h_univ.passed_count == 6 && !h_stub.universal
    && h_stub.failed_count == 2;
  ok_f = f_full.total_combinations == 8 && f_full.explored_count == 8 && !f_full.truncated_by_budget
    && f_cap.total_combinations == 16 && f_cap.explored_count == 6 && f_cap.truncated_by_budget
    && f_empty.total_combinations == 1 && f_empty.explored_count == 1;
  if ok_v && ok_h && ok_f then 106 else 0
}
"##;
    let src = link_with_driver("vacuity_hostile", driver)?;
    let unit = compile_dot_unit("vacuity_hostile_test", &src)?;
    let jit = compile_jit(&unit)?;

    let vac_js = call_jit_str(&unit, &jit, "probe_vacuous_json", &[])?;
    assert!(vac_js.contains(r#""vacuous":true"#));
    assert!(vac_js.contains(r#""error_code":"E_VACUOUS_PRECONDITION""#));
    assert!(vac_js.contains(r#""witness":[]"#));

    let hos_js = call_jit_str(&unit, &jit, "probe_hostile_paradox_json", &[])?;
    assert!(hos_js.contains(r#""universal":false"#));
    assert!(hos_js.contains(r#""error_code":"E_HOSTILE_PROFILE_FAILURE""#));
    assert!(hos_js.contains(r#""failing_profiles":["rng_const_zero","rng_const_one"]"#));

    let flt_js = call_jit_str(&unit, &jit, "probe_fault_all_json", &[])?;
    assert!(flt_js.contains(r#""total_combinations":8"#));
    assert!(flt_js.contains(r#""explored_count":8"#));
    assert!(flt_js.contains(r##"["#ok","#ok","#ok"]"##));
    assert!(flt_js.contains(r##"["#ioError","#timeout","#notFound"]"##));

    assert_4way_and_elf("vacuity_hostile_4way", &src, "int:106")
}

#[test]
fn realtime_check_profile_violations_budget_and_4way_parity() -> TestRes {
    let driver = r##"
import realtime_check.{RtFnNode, check_realtime_graph};
mk_clean_rt_graph() -> [RtFnNode] = [
  RtFnNode(id: 0, name: "ctrl_loop", is_realtime: true, is_preallocated: true, allocates_heap: true,
    has_blocking_io: false, has_external_io: false, has_structural_termination: false,
    fuel_bound: 0, own_insns: 20, callees: [1, 2]),
  RtFnNode(id: 1, name: "filter_step", is_realtime: true, is_preallocated: true, allocates_heap: false,
    has_blocking_io: false, has_external_io: false, has_structural_termination: false,
    fuel_bound: 4, own_insns: 10, callees: [1]),
  RtFnNode(id: 2, name: "clamp_pwm", is_realtime: true, is_preallocated: true, allocates_heap: false,
    has_blocking_io: false, has_external_io: false, has_structural_termination: false,
    fuel_bound: 0, own_insns: 15, callees: []),
];
mk_bad_rt_graph() -> [RtFnNode] = [
  RtFnNode(id: 0, name: "bad_entry", is_realtime: true, is_preallocated: false, allocates_heap: true,
    has_blocking_io: true, has_external_io: true, has_structural_termination: false,
    fuel_bound: 0, own_insns: 50, callees: [1]),
  RtFnNode(id: 1, name: "unbounded_rec", is_realtime: false, is_preallocated: false,
    allocates_heap: false, has_blocking_io: false, has_external_io: false,
    has_structural_termination: false, fuel_bound: 0, own_insns: 80, callees: [1]),
];
probe_bad_json() -> Utf8String = check_realtime_graph(mk_bad_rt_graph(), 0, 100).json;
main() -> int {
  clean = check_realtime_graph(mk_clean_rt_graph(), 0, 100);
  over = check_realtime_graph(mk_clean_rt_graph(), 0, 50);
  bad = check_realtime_graph(mk_bad_rt_graph(), 0, 100);
  inv = check_realtime_graph(mk_clean_rt_graph(), -1, 100);
  struct_term = check_realtime_graph([
    RtFnNode(id: 0, name: "struct_rec", is_realtime: true, is_preallocated: true,
      allocates_heap: false, has_blocking_io: false, has_external_io: false,
      has_structural_termination: true, fuel_bound: 0, own_insns: 12, callees: [0]),
  ], 0, 20);
  // total_insns = 20 + (10 * 4) + 15 = 75
  ok1 = clean.ok && clean.total_insns == 75 && clean.reachable_count == 3
    && !clean.exceeded_insn_budget && struct_term.ok && struct_term.total_insns == 12;
  ok2 = !over.ok && over.exceeded_insn_budget && over.total_insns == 75;
  ok3 = !bad.ok && bad.exceeded_insn_budget && bad.violations.len == 5;
  ok4 = !inv.ok && inv.violations.len == 1;
  if ok1 && ok2 && ok3 && ok4 then 107 else 0
}
"##;
    let src = link_with_driver("realtime_check", driver)?;
    let unit = compile_dot_unit("realtime_check_test", &src)?;
    let jit = compile_jit(&unit)?;

    let bad_js = call_jit_str(&unit, &jit, "probe_bad_json", &[])?;
    assert!(bad_js.contains(r#""ok":false"#));
    assert!(bad_js.contains(r#""reason":"heap_allocation_requires_preallocated""#));
    assert!(bad_js.contains(r#""reason":"unbounded_recursion""#));
    assert!(bad_js.contains(r#""reason":"blocking_io_forbidden""#));
    assert!(bad_js.contains(r#""reason":"external_io_forbidden""#));
    assert!(bad_js.contains(r#""reason":"instruction_budget_exceeded:130>100""#));

    assert_4way_and_elf("realtime_check_4way", &src, "int:107")
}

#[test]
fn merkle_replay_blake3_vectors_tamper_detection_and_4way_parity() -> TestRes {
    let driver = r##"
import b3_compress.{b3_digest_hex, b3_hash_bytes};
import merkle_replay.{
  ReplayEvidenceBundle,
  ReplayStepEvent,
  append_event,
  finalize_bundle,
  flip_event_bit,
  new_replay_builder,
  verify_chain,
};
mk_key32() -> [int] = for i in 0..<32 { (i * 7 + 13) mod 256 };
mk_bundle5() -> ReplayEvidenceBundle {
  b0 = new_replay_builder(mk_key32());
  b1 = loop i {
    initial .cur = b0;
    while i < 5;
    ev = ReplayStepEvent(seq: i, capability: "fs.read",
      inputs_payload: [i + 1, i + 2, i + 3, i + 4], outputs_payload: [100 + i, 200 + i],
      outcome_atom: "#ok");
    cur' = append_event(cur, ev);
  }.cur;
  finalize_bundle(b1)
}
probe_b3_empty() -> Utf8String = b3_digest_hex(b3_hash_bytes([]));
probe_b3_abc() -> Utf8String = b3_digest_hex(b3_hash_bytes([97, 98, 99]));
probe_b3_2500() -> Utf8String = b3_digest_hex(b3_hash_bytes(for i in 0..<2500 { i mod 251 }));
probe_ok_json() -> Utf8String = verify_chain(mk_bundle5()).json;
probe_tamper2_json() -> Utf8String = verify_chain(flip_event_bit(mk_bundle5(), 2, 0, 1, 3)).json;
main() -> int {
  bun = mk_bundle5();
  v_ok = verify_chain(bun);
  v_t0 = verify_chain(flip_event_bit(bun, 0, 1, 0, 0));
  v_t2 = verify_chain(flip_event_bit(bun, 2, 0, 1, 3));
  v_t3 = verify_chain(flip_event_bit(bun, 3, 2, 5, 7));
  v_t4 = verify_chain(flip_event_bit(bun, 4, 3, 0, 1));
  bad_magic = verify_chain(bun with { magic = "ZEDRLOG2" });
  unfin = verify_chain(bun with { finalized = false });
  bad_root = verify_chain(bun with { root_hash = [0] });
  wrong_key = verify_chain(bun with { key32 = for i in 0..<32 { (i + 1) mod 256 } });
  emp_bun = finalize_bundle(new_replay_builder(mk_key32()));
  v_emp = verify_chain(emp_bun);
  ok1 = v_ok.ok && v_ok.verified_count == 5 && v_ok.tampered_index == -1;
  ok2 = !v_t0.ok && v_t0.tampered_index == 0 && !v_t2.ok && v_t2.tampered_index == 2
    && !v_t3.ok && v_t3.tampered_index == 3 && !v_t4.ok && v_t4.tampered_index == 4;
  ok3 = !bad_magic.ok && !unfin.ok && !bad_root.ok && !wrong_key.ok && wrong_key.tampered_index == 0
    && v_emp.ok && v_emp.verified_count == 0;
  if ok1 && ok2 && ok3 then 108 else 0
}
"##;
    let src = link_with_driver("merkle_replay", driver)?;
    let unit = compile_dot_unit("merkle_replay_test", &src)?;
    let jit = compile_jit(&unit)?;

    assert_eq!(
        call_jit_str(&unit, &jit, "probe_b3_empty", &[])?,
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    assert_eq!(
        call_jit_str(&unit, &jit, "probe_b3_abc", &[])?,
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    let h2500 = call_jit_str(&unit, &jit, "probe_b3_2500", &[])?;
    assert_eq!(h2500.len(), 64, "2500-byte multi-chunk BLAKE3 hex len");
    assert_eq!(
        h2500,
        call_jit_str(&unit, &jit, "probe_b3_2500", &[])?,
        "multi-chunk BLAKE3 must be deterministic"
    );

    let ok_js = call_jit_str(&unit, &jit, "probe_ok_json", &[])?;
    assert!(ok_js.contains(r#""magic":"ZEDRLOG3""#));
    assert!(ok_js.contains(r#""ok":true"#));
    assert!(ok_js.contains(r#""verified_count":5"#));
    assert!(ok_js.contains(r#""tampered_index":-1"#));

    let t2_js = call_jit_str(&unit, &jit, "probe_tamper2_json", &[])?;
    assert!(t2_js.contains(r#""ok":false"#));
    assert!(t2_js.contains(r#""tampered_index":2"#));
    assert!(t2_js.contains(r#""error_code":"E_REPLAY_CHAIN_TAMPERED""#));

    assert_4way_and_elf("merkle_replay_4way", &src, "int:108")
}
