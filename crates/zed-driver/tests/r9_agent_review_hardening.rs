#![forbid(unsafe_code)]
//! Verification, adversarial hardening, and 4-way differential parity suite for pure-Zed
//! `zed/tooling/agent_review/` (`R9-02c/verification-hardening` & `R9-04c/agent-review-surface`):
//! hygiene/CanonFmt/ZedDoc, BFS context packing, offline O(1) explain catalog, authority diff &
//! relate_runs, typed ?holes gate, proof-vs-binary check reconciliation & --distrust, vacuity /
//! --hostile / --fault-all, Tarjan-SCC @realtime verifier, and keyed BLAKE3 ZEDRLOG3 Merkle replay.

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
use zed_hash::Hasher;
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

fn compile_driver_jit(
    label: &str,
    driver: &str,
) -> Result<(String, CompiledUnit, JitModule), Box<dyn Error>> {
    let src = link_with_driver(label, driver)?;
    let unit = compile_dot_unit(label, &src)?;
    let jit = compile_jit(&unit)?;
    Ok((src, unit, jit))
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

fn check_probes(unit: &CompiledUnit, jit: &JitModule, specs: &[(&str, &str)]) -> TestRes {
    for &(fn_name, packed) in specs {
        let js = call_jit_str(unit, jit, fn_name, &[])?;
        for n in packed.split("||") {
            assert!(js.contains(n), "[{fn_name}] missing `{n}` in: {js}");
        }
    }
    Ok(())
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
        let (mut in_fn, mut fstart) = (false, 0usize);
        for (ln, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", ln + 1);
            let skip = [
                " ",
                "/",
                "import ",
                "struct ",
                "local struct ",
                "type ",
                "local type ",
            ]
            .iter()
            .any(|p| line.starts_with(p));
            if !skip && line.contains('(') && !line.ends_with(';') && !line.ends_with('}') {
                (in_fn, fstart) = (true, ln + 1);
            } else if in_fn && (line == "}" || line == "};") {
                assert!((ln + 1) - fstart < 80, "{rel}:{fstart} fn > 80 LOC");
                in_fn = false;
            }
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
        let (mut i1, mut i2) = (Interner::new(), Interner::new());
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
        assert!(
            p1.errors.is_empty() && p2.errors.is_empty(),
            "{rel} parse err"
        );
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )?;
        let cw = compile_workspace_file(&abs, dot_pkg_cfg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel}:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    assert!(
        fmt_drifts.is_empty(),
        "DotAssign drift in {} file(s):\n{}",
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
    let (src, unit, jit) = compile_driver_jit("ctx_pack", driver)?;

    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_full_json",
                r#""schema":"zed.context.v1"||"truncated":false||"included_ids":[0,1,2,3,4]||"capabilities":["fs.read","fs.write"]||"contracts":["@ensure(result >= 0)"]"#,
            ),
            (
                "probe_trunc_json",
                r#""truncated":true||"tokens_used":20||"included_ids":[0,1]||"omitted_ids":[2,3]"#,
            ),
            (
                "probe_trunc_md",
                "# Zed Context Pack||### app.entry (depth 0, 10 tokens)||### app.left (depth 1, 10 tokens)",
            ),
        ],
    )?;
    assert!(!call_jit_str(&unit, &jit, "probe_trunc_md", &[])?.contains("### app.right"));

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
    let (src, unit, jit) = compile_driver_jit("explain_cat", driver)?;

    let codes = "E_CAPABILITY_DENIED:capabilities|E_NON_IDEMPOTENT_RETRY:effects|\
E_CONCURRENT_EXTERNAL_EFFECT:effects|E_VACUOUS_PRECONDITION:verification|\
E_HOLE_REMAINING:holes|E_REALTIME_VIOLATION:realtime|E_CLAIMED_CHECK_MISSING:verification|\
W_UNACCOUNTED_CHECK:verification|E_CAPABILITY_ESCALATION:authority|E_REPLAY_CHAIN_TAMPERED:replay|\
E_HOSTILE_PROFILE_FAILURE:testing|E_FAULT_BRANCH_UNHANDLED:testing|E_UNHANDLED_FAILURE:types|\
E_NON_EXHAUSTIVE_MATCH:types|E_DOT_EXPOSED_UNBOUND_BLOCK:syntax|E_DUPLICATE_NEXT_STATE_ASSIGN:generations";
    let all_js = call_jit_str(&unit, &jit, "probe_all", &[])?;
    for (idx, pair) in codes.split('|').enumerate() {
        let (code, cat) = pair.split_once(':').ok_or("bad pair")?;
        assert_eq!(
            call_jit_int(&unit, &jit, "probe_id", &[code])?,
            (idx + 1) as i64,
            "{code}"
        );
        let js = call_jit_str(&unit, &jit, "probe_json", &[code])?;
        for needle in [
            r#""found":true"#,
            &format!(r#""code":"{code}""#),
            &format!(r#""category":"{cat}""#),
            r#""summary":""#,
            r#""rationale":""#,
            r#""fix_plan":""#,
            r#""spec_ref":"design/"#,
        ] {
            assert!(js.contains(needle), "{code} missing {needle}: {js}");
        }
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
  DryRunStep, FnSpec, ModuleSpec, RunObservation, diff_authority, relate_runs,
  render_dry_run_plan_json, render_module_spec_json,
};
mk_fn(n: Utf8String, caps: [Utf8String], effs: [Utf8String], idemp: bool) -> FnSpec = FnSpec(
  name: n, signature: "(id: int) -> int", capabilities: caps, effects: effs,
  contracts: ["@ensure(result >= 0)"], foreign_calls: [], assumptions: [], bug_markers: [],
  idempotent_write: idemp,
);
mk_old_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.0",
  functions: [mk_fn("read_balance", ["fs.read", "fs.write"], ["readsExternal"], true)]);
mk_escalated_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.1.0", functions: [
  FnSpec(name: "read_balance", signature: "(id: int) -> int",
    capabilities: ["fs.read", "fs.write", "net.send"], effects: ["readsExternal", "writesExternal"],
    contracts: ["@ensure(result >= 0)"], foreign_calls: ["libc.send"],
    assumptions: ["assume_non_null"], bug_markers: ["#bug:legacy_parse"], idempotent_write: false),
]);
mk_renamed_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.1",
  functions: [mk_fn("fetch_balance_v2", ["fs.write", "fs.read"], ["readsExternal"], true)]);
mk_narrowed_spec() -> ModuleSpec = ModuleSpec(module_name: "svc.ledger", version: "1.0.2",
  functions: [mk_fn("read_balance", ["fs.read"], ["readsExternal"], true)]);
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
  idemp_drop = diff_authority(old_s, ModuleSpec(module_name: "svc.ledger", version: "1.0.3",
    functions: [mk_fn("read_balance", ["fs.read", "fs.write"], ["readsExternal"], false)]));
  multi_old = ModuleSpec(module_name: "m", version: "1",
    functions: [mk_fn("w", [], [], false), mk_fn("p", [], [], true)]);
  multi_reg = diff_authority(multi_old, ModuleSpec(module_name: "m", version: "2",
    functions: [mk_fn("w", [], [], true), mk_fn("p", [], [], false)]));
  ren_nar_eff = diff_authority(old_s, ModuleSpec(module_name: "svc.ledger", version: "1.0.4",
    functions: [mk_fn("renamed_fn", ["fs.read", "fs.write"], [], true)]));
  s0 = [DryRunStep(seq: 0, capability: "fs.read", target: "a", writes_external: false, idempotent: true, detail: "get")];
  s1 = [DryRunStep(seq: 0, capability: "fs.write", target: "b", writes_external: true, idempotent: true, detail: "put")];
  r_a = RunObservation(run_label: "r1", schedule_id: 1, secret_tag: 10, grants: ["fs.read"], output_digest: "deadbeef", effect_plan: s0);
  r_same = RunObservation(run_label: "r2", schedule_id: 2, secret_tag: 20, grants: ["fs.read", "clock"], output_digest: "deadbeef", effect_plan: s0);
  r_secret = RunObservation(run_label: "r3", schedule_id: 1, secret_tag: 99, grants: ["fs.read"], output_digest: "cafebabe", effect_plan: s0);
  r_sched = RunObservation(run_label: "r4", schedule_id: 7, secret_tag: 10, grants: ["fs.read"], output_digest: "deadbeef", effect_plan: s1);
  r_grant = RunObservation(run_label: "r5", schedule_id: 1, secret_tag: 10, grants: ["fs.read", "net.send"], output_digest: "00112233", effect_plan: s0);
  rel_ok = relate_runs(r_a, r_same);
  rel_sec = relate_runs(r_a, r_secret);
  rel_sch = relate_runs(r_a, r_sched);
  rel_gr = relate_runs(r_a, r_grant);
  ok1 = esc.capability_escalation && esc.widened_capabilities.len == 1 && esc.widened_effects.len == 1
    && esc.added_foreign.len == 1 && esc.added_assume.len == 1 && esc.added_bug.len == 1;
  ok2 = !ren.capability_escalation && ren.renamed_only && !nar.capability_escalation
    && nar.narrowed_capabilities.len == 1 && idemp_drop.capability_escalation
    && multi_reg.capability_escalation && !ren_nar_eff.renamed_only;
  ok3 = rel_ok.schedule_invariant && rel_ok.secret_invariant && rel_ok.grant_invariant
    && !rel_sec.secret_invariant && !rel_sch.schedule_invariant && !rel_gr.grant_invariant;
  if ok1 && ok2 && ok3 then 103 else 0
}
"##;
    let (src, unit, jit) = compile_driver_jit("spec_diff", driver)?;

    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_spec_json",
                r#""schema":"zed.spec.v1"||"capabilities":["fs.read","fs.write"]"#,
            ),
            (
                "probe_esc_json",
                r##""capability_escalation":true||"widened_capabilities":["net.send"]||"added_foreign":["libc.send"]||"added_assume":["assume_non_null"]||"added_bug":["#bug:legacy_parse"]"##,
            ),
            (
                "probe_ren_json",
                r#""capability_escalation":false||"renamed_only":true"#,
            ),
            (
                "probe_nar_json",
                r#""capability_escalation":false||"narrowed_capabilities":["fs.write"]"#,
            ),
            (
                "probe_dry_json",
                r#""has_external_writes":true||"all_writes_idempotent":false"#,
            ),
        ],
    )?;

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
    let (src, unit, jit) = compile_driver_jit("typed_holes", driver)?;

    let goals_js = call_jit_str(&unit, &jit, "probe_goals_json", &[])?;
    let pos_a = goals_js.find("?step_a").ok_or("missing ?step_a")?;
    let pos_b = goals_js.find("?step_b").ok_or("missing ?step_b")?;
    assert!(pos_a < pos_b, "holes must be sorted canonically");
    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_goals_json",
                r#""schema":"zed.holes.v1"||"hole_count":2||"expected_type":"int[0..=255]"||"refined_interval":"[0, 255]"||"in_scope_bindings":[{"name":"a","type":"int[0..=15]"},{"name":"z","type":"bool"}]||"allowed_effects":["pure","readsExternal"]"#,
            ),
            (
                "probe_reject_holes",
                r#""allowed":false||"error_code":"E_HOLE_REMAINING"||"blocking_ids":["?step_a","?step_b"]"#,
            ),
            (
                "probe_allow_empty_holes",
                r#""allowed":true||"error_code":"""#,
            ),
        ],
    )?;

    assert_4way_and_elf("typed_holes_4way", &src, "int:104")
}

#[test]
fn proof_reconcile_mismatch_distrust_gen_and_4way_parity() -> TestRes {
    let driver = r##"
import proof_reconcile.{CheckObligation, EmittedCheck, ParamDomainSpec, generate_distrust_inputs_json, reconcile_proof_checks};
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
  // Adversarial: same site_id with mismatched kind or fn_name MUST fail reconciliation.
  spoof = reconcile_proof_checks(
    [CheckObligation(site_id: 10, fn_name: "foo", kind: "div_zero", claimed_elided: false,
      has_verified_proof: false)],
    [EmittedCheck(site_id: 10, fn_name: "bar", kind: "bounds", trap_opcode: "ud2")],
  );
  ok_clean = clean.ok && clean.proved_elisions == 1 && clean.emitted_verified == 1
    && clean.missing_check_errors == 0 && clean.unaccounted_warnings == 0;
  ok_bad = !bad.ok && bad.missing_check_errors == 1 && bad.unaccounted_warnings == 1
    && !spoof.ok && spoof.missing_check_errors == 1 && spoof.unaccounted_warnings == 1;
  if ok_clean && ok_bad then 105 else 0
}
"##;
    let (src, unit, jit) = compile_driver_jit("proof_reconcile", driver)?;

    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_mismatch_json",
                r#""ok":false||"proved_elisions":1||"missing_check_errors":2||"unaccounted_warnings":2||"code":"E_CLAIMED_CHECK_MISSING"||"code":"W_UNACCOUNTED_CHECK""#,
            ),
            (
                "probe_distrust_json",
                r##""schema":"zed.distrust.v1"||"kind":"int"||"kind":"float"||"NaN"||"kind":"slice"||"kind":"union"||"#customErr""##,
            ),
        ],
    )?;

    assert_4way_and_elf("proof_reconcile_4way", &src, "int:105")
}

#[test]
fn vacuity_hostile_fault_all_and_4way_parity() -> TestRes {
    let driver = r##"
import interval_probe.{DomainRange, IntervalAtom};
import vacuity_hostile.{FaultSite, HostileOutcome, PreconditionSpec, build_hostile_profile_outcomes,
  evaluate_hostile_profiles, explore_fault_all, probe_precondition_vacuity};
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
  // Adversarial: 64-bit i64::MAX must be sat; OOB var_id must fail closed; 6x dup profile_id 0 != universal.
  v_big = probe_precondition_vacuity(PreconditionSpec(contract_name: "c_i64max", num_vars: 1,
    var_domains: [], atoms: [IntervalAtom(var_id: 0, op: 4, bound: 9223372036854775807)]));
  v_oob = probe_precondition_vacuity(PreconditionSpec(contract_name: "c_oob", num_vars: 1,
    var_domains: [], atoms: [IntervalAtom(var_id: 5, op: 0, bound: 0)]));
  h_dup = evaluate_hostile_profiles("spoof", for _ in 0..<6 {
    HostileOutcome(profile_id: 0, passed: true, stub_only_pass: false, detail: "dup")
  });
  h_conf = evaluate_hostile_profiles("conf", [
    HostileOutcome(profile_id: 0, passed: true, stub_only_pass: false, detail: "p"),
    HostileOutcome(profile_id: 0, passed: false, stub_only_pass: false, detail: "f"),
    HostileOutcome(profile_id: 0, passed: false, stub_only_pass: false, detail: "f2"),
  ]);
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
    && (v_sat.witness[0] else #outOfBounds -> -1) == 3 && !v_big.vacuous
    && (v_big.witness[0] else #outOfBounds -> 0) == 9223372036854775807 && v_oob.vacuous;
  ok_h = h_univ.universal && h_univ.passed_count == 6 && !h_stub.universal && h_stub.failed_count == 2
    && !h_dup.universal && h_dup.passed_count == 1 && !h_conf.universal && h_conf.passed_count == 0
    && h_conf.failed_count == 1 && h_conf.failing_profiles.len == 1;
  ok_f = f_full.total_combinations == 8 && f_full.explored_count == 8 && !f_full.truncated_by_budget
    && f_cap.total_combinations == 16 && f_cap.explored_count == 6 && f_cap.truncated_by_budget
    && f_empty.total_combinations == 1 && f_empty.explored_count == 1;
  if ok_v && ok_h && ok_f then 106 else 0
}
"##;
    let (src, unit, jit) = compile_driver_jit("vacuity_hostile", driver)?;

    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_vacuous_json",
                r#""vacuous":true||"error_code":"E_VACUOUS_PRECONDITION"||"witness":[]"#,
            ),
            (
                "probe_hostile_paradox_json",
                r#""universal":false||"error_code":"E_HOSTILE_PROFILE_FAILURE"||"failing_profiles":["rng_const_zero","rng_const_one"]"#,
            ),
            (
                "probe_fault_all_json",
                r##""total_combinations":8||"explored_count":8||["#ok","#ok","#ok"]||["#ioError","#timeout","#notFound"]"##,
            ),
        ],
    )?;

    assert_4way_and_elf("vacuity_hostile_4way", &src, "int:106")
}

#[test]
fn realtime_check_profile_violations_budget_and_4way_parity() -> TestRes {
    let driver = r##"
import realtime_check.{RtFnNode, check_realtime_graph};
mk_rt(id: int[0..], nm: Utf8String, st: bool, fuel: int[0..], ins: int[0..], cs: [int]) -> RtFnNode =
  RtFnNode(id:, name: nm, is_realtime: true, is_preallocated: true, allocates_heap: false,
    has_blocking_io: false, has_external_io: false, has_structural_termination: st,
    fuel_bound: fuel, own_insns: ins, callees: cs);
mk_clean_rt_graph() -> [RtFnNode] = [
  mk_rt(0, "ctrl_loop", false, 0, 20, [1, 2]) with { allocates_heap = true },
  mk_rt(1, "filter_step", false, 4, 10, [1]),
  mk_rt(2, "clamp_pwm", false, 0, 15, []),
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
  struct_term = check_realtime_graph([mk_rt(0, "struct_rec", true, 0, 12, [0])], 0, 20);
  mut_ok = check_realtime_graph([mk_rt(0, "a", false, 0, 100, [1]), mk_rt(1, "b", false, 4, 10, [0])], 0, 200);
  unres = check_realtime_graph([mk_rt(0, "a", false, 0, 10, [99])], 0, 200);
  // Round-8 regression: mixed SCC `0(fuel=10)->1(struct)->2(unstruct)->1,0` has unbounded `1<->2` sub-cycle,
  // while `0(fuel=10)->1(struct)->2(struct)->1,0` is sound.
  mix_bad = check_realtime_graph([mk_rt(0, "a", false, 10, 5, [1]), mk_rt(1, "b", true, 0, 5, [2]), mk_rt(2, "c", false, 0, 5, [1, 0])], 0, 500);
  mix_ok = check_realtime_graph([mk_rt(0, "a", false, 10, 5, [1]), mk_rt(1, "b", true, 0, 5, [2]), mk_rt(2, "c", true, 0, 5, [1, 0])], 0, 500);
  ok1 = clean.ok && clean.total_insns == 75 && clean.reachable_count == 3
    && !clean.exceeded_insn_budget && struct_term.ok && struct_term.total_insns == 12 && mix_ok.ok;
  ok2 = !over.ok && over.exceeded_insn_budget && over.total_insns == 75
    && !mut_ok.ok && mut_ok.total_insns >= 440 && mut_ok.exceeded_insn_budget && !unres.ok && !mix_bad.ok;
  ok3 = !bad.ok && bad.exceeded_insn_budget && bad.violations.len == 5;
  ok4 = !inv.ok && inv.violations.len == 1;
  if ok1 && ok2 && ok3 && ok4 then 107 else 0
}
"##;
    let (src, unit, jit) = compile_driver_jit("realtime_check", driver)?;

    check_probes(
        &unit,
        &jit,
        &[(
            "probe_bad_json",
            r#""ok":false||"reason":"heap_allocation_requires_preallocated"||"reason":"unbounded_recursion"||"reason":"blocking_io_forbidden"||"reason":"external_io_forbidden"||"reason":"instruction_budget_exceeded:130>100""#,
        )],
    )?;

    assert_4way_and_elf("realtime_check_4way", &src, "int:107")
}

#[test]
fn merkle_replay_blake3_vectors_tamper_detection_and_4way_parity() -> TestRes {
    let driver = r##"
import b3_compress.{b3_digest_hex, b3_hash_bytes};
import codec.{int_to_dec};
import merkle_replay.{
  ReplayEvidenceBundle, ReplayStepEvent, append_event, compute_merkle_root, finalize_bundle,
  flip_event_bit, new_replay_builder, verify_chain,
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
probe_b3_framed() -> Utf8String {
  // Exact byte frame of `zed_hash::Hasher::with_domain("v") + write_bytes(2500 B)` (> 2 chunks).
  p = [0, 1, 0, 0, 0, 0, 0, 0, 0, 118, 9, 196, 9, 0, 0, 0, 0, 0, 0]
    .concat(for i in 0..<2500 { i mod 251 });
  b3_digest_hex(b3_hash_bytes(p))
}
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
  // Adversarial: CVE-2012-2459 odd-leaf duplication, leaf/node domain sep, short key, i64::MIN dec.
  k32 = mk_key32();
  l0 = b3_hash_bytes([1]);
  l1 = b3_hash_bytes([2]);
  l2 = b3_hash_bytes([3]);
  r3 = b3_digest_hex(compute_merkle_root(k32, [l0, l1, l2]));
  r4 = b3_digest_hex(compute_merkle_root(k32, [l0, l1, l2, l2]));
  r1_raw = b3_digest_hex(l0);
  r1_dom = b3_digest_hex(compute_merkle_root(k32, [l0]));
  r2 = compute_merkle_root(k32, [l0, l1]);
  r1_of_r2 = compute_merkle_root(k32, [r2]);
  bad_klen = verify_chain(finalize_bundle(new_replay_builder([1, 2, 3])));
  bad_u8_k = verify_chain(bun with { key32 = for i in 0..<32 { (i * 7 + 13) mod 256 + (if i == 0 then 256 else 0) } });
  ev2_bad = match bun.events[2] {
    #outOfBounds -> bun,
    r -> bun with { events = bun.events.set(2, r with { event = r.event with { inputs_payload = [259, 4, 5, 6] } }) else #outOfBounds -> [] },
  };
  v_u8_p = verify_chain(ev2_bad);
  min_dec = int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808";
  ok1 = v_ok.ok && v_ok.verified_count == 5 && v_ok.tampered_index == -1;
  ok2 = !v_t0.ok && v_t0.tampered_index == 0 && !v_t2.ok && v_t2.tampered_index == 2
    && !v_t3.ok && v_t3.tampered_index == 3 && !v_t4.ok && v_t4.tampered_index == 4
    && !v_u8_p.ok && v_u8_p.tampered_index == 2;
  ok3 = !bad_magic.ok && !unfin.ok && !bad_root.ok && !wrong_key.ok && wrong_key.tampered_index == 0
    && v_emp.ok && v_emp.verified_count == 0 && r3 != r4 && r1_dom != r1_raw
    && b3_digest_hex(r1_of_r2) != b3_digest_hex(r2) && !bad_klen.ok && !bad_u8_k.ok && min_dec;
  if ok1 && ok2 && ok3 then 108 else 0
}
"##;
    let (src, unit, jit) = compile_driver_jit("merkle_replay", driver)?;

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
    let mut rh = Hasher::with_domain("v");
    let pay: Vec<u8> = (0..2500).map(|i| (i % 251) as u8).collect();
    rh.write_bytes(&pay);
    assert_eq!(
        call_jit_str(&unit, &jit, "probe_b3_framed", &[])?,
        rh.finish().to_hex(),
        "2500-byte multi-chunk BLAKE3 must match Rust blake3 bit-for-bit"
    );

    check_probes(
        &unit,
        &jit,
        &[
            (
                "probe_ok_json",
                r#""magic":"ZEDRLOG3"||"ok":true||"verified_count":5||"tampered_index":-1"#,
            ),
            (
                "probe_tamper2_json",
                r#""ok":false||"tampered_index":2||"error_code":"E_REPLAY_CHAIN_TAMPERED""#,
            ),
        ],
    )?;

    assert_4way_and_elf("merkle_replay_4way", &src, "int:108")
}
