//! Comprehensive positive, negative, 4-way differential parity, real C FFI
//! return-refinement smuggling, and selfhost lockstep parity suite for Step 6
//! (Gardel Tier-A Developer & Agent Tooling).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    AstCursor, BuildConfig, CompatClass, CompileConfig, DocSiteConfig, LawCategory,
    MAX_STANDALONE_AOT_BYTES, MockPortHost, OracleConfig, PackageConfig, PortCaps, RunConfig,
    SyntaxMode, ValueCursor, build_aot, build_doc_site_from_workspace, check_black_box_unit,
    compile_source_with_mode, decode_and_verify_trace_jsonl, diff_compat_paths,
    diff_compat_sources, encode_trace_jsonl, extract_doc_module_source, extract_doc_workspace,
    format_doc_issue, link_workspace_to_source, load_workspace_from_file, query_relevant_laws,
    record_trace_unit, render_black_box_report, render_compat_diff_json, render_compat_diff_plain,
    render_module_markdown, render_relevant_laws, render_trace_check_json,
    render_trace_check_plain, replay_check_trace, run_jit, verify_differential_with_mode,
    verify_doc_workspace,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_gardel_parity_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn compile_shared_c_lib(dir: &Path, name: &str, c_src: &str) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join(format!("{name}.c"));
    let so_path = dir.join(format!("lib{name}.so"));
    fs::write(&c_path, c_src)?;
    let out = Command::new("cc")
        .args([
            "-std=c11", "-shared", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&so_path)
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "cc shared build `{name}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(so_path)
}

#[test]
fn feature1_diff_compat_positive_and_negative_controls() -> TestRes {
    let old_src = r#"
@foreign struct Packet { a: u8, b: u32 }
@foreign("libm.so.6", "c_f")
c_f: (x: i32) -> i32;
type Score = int[0..=100];
struct Config { host: Utf8String }
interface Monoid { op: (int, int) -> int, law assoc(a: int, b: int, c: int) = a + (b + c) == (a + b) + c }
CONST_LIMIT: int[0..=100] = 50;
f(x: int[0..=10]) -> int[0..=100] | #divByZero = x;
g(m: MainArgs, x: int) -> int { m.stdout <- "hi"; x }
keep_me(x: int) -> int = x;
"#;
    // Purely compatible evolution: widen param, narrow return, drop failure atom, drop port, add optional param & new export & optional struct field.
    let compat_new = r#"
@foreign struct Packet { a: u8, b: u32 }
@foreign("libm.so.6", "c_f")
c_f: (x: i32) -> i32;
type Score = int[0..=100];
struct Config { host: Utf8String, port: int = 8080 }
interface Monoid { op: (int, int) -> int, law assoc(a: int, b: int, c: int) = a + (b + c) == (a + b) + c }
CONST_LIMIT: int[0..=50] = 50;
f(x: int[0..=100], extra: int = 0) -> int[0..=50] = x;
g(m: MainArgs, x: int) -> int = x;
keep_me(x: int) -> int = x;
bonus(x: int) -> int = x + 1;
"#;
    let ok_rep = diff_compat_sources(
        "old.zed",
        old_src,
        "new.zed",
        compat_new,
        SyntaxMode::DotAssign,
    )?;
    assert!(ok_rep.compatible, "expected compatible: {ok_rep:?}");
    assert_eq!(ok_rep.breaking_count, 0);
    assert!(ok_rep.compatible_count >= 5, "{ok_rep:?}");
    let reasons: BTreeSet<&str> = ok_rep.changes.iter().map(|c| c.reason).collect();
    assert!(reasons.contains("param-domain-widened"), "{reasons:?}");
    assert!(reasons.contains("return-domain-narrowed"), "{reasons:?}");
    assert!(reasons.contains("failure-atom-removed"), "{reasons:?}");
    assert!(reasons.contains("optional-param-added"), "{reasons:?}");
    assert!(reasons.contains("export-added"), "{reasons:?}");
    assert!(reasons.contains("port-capability-removed"), "{reasons:?}");
    assert!(
        reasons.contains("struct-optional-field-added"),
        "{reasons:?}"
    );
    assert!(render_compat_diff_json(&ok_rep).contains("\"compatible\":true"));
    assert!(render_compat_diff_plain(&ok_rep).contains("COMPATIBLE"));

    // Breaking evolution: narrow param, widen return, add failure atom, add port, remove export, drift @foreign ABI layout!
    let breaking_new = r#"
@foreign struct Packet { a: u8, b: u64 }
@foreign("libm.so.6", "c_f")
c_f: (x: i64) -> i32;
type Score = int[0..=200];
struct Config { host: Utf8String, required_token: Utf8String }
interface Monoid { op: (int, int) -> int }
CONST_LIMIT: int[0..=200] = 50;
f(x: int[0..=5]) -> int[0..=200] | #divByZero | #overflow = x;
g(m: MainArgs, x: int) -> int { m.stdout <- "hi"; m.fs; x }
"#;
    let brk_rep = diff_compat_sources(
        "old.zed",
        old_src,
        "brk.zed",
        breaking_new,
        SyntaxMode::DotAssign,
    )?;
    assert!(!brk_rep.compatible);
    assert!(brk_rep.breaking_count >= 7, "{brk_rep:?}");
    let brk_reasons: BTreeSet<&str> = brk_rep
        .changes
        .iter()
        .filter(|c| c.class == CompatClass::Breaking)
        .map(|c| c.reason)
        .collect();
    for want in [
        "param-domain-narrowed",
        "return-domain-widened",
        "failure-atom-added",
        "port-capability-added",
        "export-removed",
        "abi-layout-drift",
        "struct-required-field-added",
    ] {
        assert!(
            brk_reasons.contains(want),
            "missing `{want}` in {brk_reasons:?}"
        );
    }
    assert!(render_compat_diff_json(&brk_rep).contains("\"compatible\":false"));
    assert!(render_compat_diff_plain(&brk_rep).contains("BREAKING"));

    // Directory comparison mode.
    let tmp = TempDirGuard::new("compat_dir")?;
    let d_old = tmp.path().join("old");
    let d_new = tmp.path().join("new");
    fs::create_dir_all(&d_old)?;
    fs::create_dir_all(&d_new)?;
    fs::write(d_old.join("api.zed"), "pub_f(x: int[0..=10]) -> int = x;\n")?;
    fs::write(d_new.join("api.zed"), "pub_f(x: int[0..=20]) -> int = x;\n")?;
    let dir_rep = diff_compat_paths(
        &d_old.display().to_string(),
        &d_new.display().to_string(),
        SyntaxMode::DotAssign,
    )?;
    assert!(dir_rep.compatible && dir_rep.compatible_count == 1);
    Ok(())
}

#[test]
fn feature3_trace_record_replay_check_and_4way_parity() -> TestRes {
    let src = r#"
compute(x: int) -> int = (x * 3) + 7;
main(m: MainArgs) -> int {
  m.stdout <- "step-1";
  m.stdout <- "step-2";
  compute(11)
}
"#;
    let unit = compile_source_with_mode(
        "trace_prog.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let caps = PortCaps::stdio();
    let cfg = RunConfig {
        port_caps: caps.clone(),
        ..RunConfig::default()
    };
    let mock = MockPortHost::new(caps).with_clock(1_000_000_000, 100, 10);
    let trace = record_trace_unit(&unit, src, &cfg, mock)?;
    assert_eq!(trace.live_objects, 0);
    assert_eq!(trace.return_canonical, "int:40");
    assert_eq!(trace.events.len(), 2);
    assert_eq!(trace.merkle_root.len(), 64);

    let jsonl = encode_trace_jsonl(&trace);
    let (decoded, _) = decode_and_verify_trace_jsonl(&jsonl)?;
    assert_eq!(decoded.merkle_root, trace.merkle_root);
    assert_eq!(decoded.trace_digest, trace.trace_digest);

    // Clean replay via MockPortHost must match bit-for-bit with live_objects == 0.
    let ok = replay_check_trace(&unit, src, &jsonl, &cfg)?;
    assert!(ok.matched, "expected clean replay: {ok:?}");
    assert_eq!(ok.live_objects, 0);
    assert_eq!(ok.events_verified, 2);
    assert!(render_trace_check_json(&ok).contains("\"matched\":true"));
    assert!(render_trace_check_plain(&ok).contains("MATCHED"));

    // Negative control 1: tampered JSONL trace fails closed!
    let tampered = jsonl.replacen("step-1", "step-X", 1);
    let tamper_v2 = jsonl.replacen("\"int:40\"", "\"int:41\"", 1);
    assert!(decode_and_verify_trace_jsonl(&tamper_v2).is_err());
    assert!(replay_check_trace(&unit, src, &tamper_v2, &cfg).is_err());
    let _ = tampered;

    // Negative control 2: program modified to diverge in output and return value -> structured diff!
    let drifted_src = r#"
compute(x: int) -> int = (x * 3) + 8;
main(m: MainArgs) -> int {
  m.stdout <- "step-1";
  m.stdout <- "DRIFT";
  compute(11)
}
"#;
    let drifted_unit = compile_source_with_mode(
        "trace_prog.zed",
        drifted_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let div_rep = replay_check_trace(&drifted_unit, drifted_src, &jsonl, &cfg)?;
    assert!(!div_rep.matched);
    assert_eq!(div_rep.live_objects, 0);
    let div_kinds: BTreeSet<&str> = div_rep.divergences.iter().map(|d| d.kind).collect();
    assert!(div_kinds.contains("return_value"), "{div_kinds:?}");
    assert!(div_kinds.contains("stdout"), "{div_kinds:?}");
    assert!(div_kinds.contains("port_call"), "{div_kinds:?}");
    assert!(div_kinds.contains("merkle_root"), "{div_kinds:?}");
    assert!(render_trace_check_plain(&div_rep).contains("DIVERGENCE"));

    // 4-way differential parity on pure core of traced program (< 1 MB stripped AOT ELF).
    let pure_src = "compute(x: int) -> int = (x * 3) + 7;\nmain() -> int = compute(11);\n";
    let oracle = OracleConfig::default();
    let rep =
        verify_differential_with_mode("trace_pure", pure_src, &oracle, SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, "int:40");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn feature4_foreign_return_refinements_block_smuggling_jit_and_aot_and_bindings() -> TestRes {
    let tmp = TempDirGuard::new("ffi_refine")?;
    let c_src = r#"
#include <stdint.h>
int64_t c_get_percent(int32_t mode) {
    if (mode == 0) return 42;
    if (mode == 1) return 150;
    if (mode == 2) return -5;
    if (mode == 3) return 257;
    return 0;
}
"#;
    let so = compile_shared_c_lib(tmp.path(), "gardel_pct", c_src)?;
    let so_str = so.display().to_string();

    // Positive: refined @foreign return with failure atom catches ALL out-of-domain smuggling (150, -5, 257)!
    let zed_src = format!(
        r#"
@foreign("{so_str}", "c_get_percent")
get_pct: (mode: i32) -> int[0..=100] | #ffiRangeError;

use_pct(mode: i32) -> int {{
  match get_pct(mode) {{
    #ffiRangeError -> -999,
    p -> p + 1000,
  }}
}}

main() -> int {{
  a = use_pct(0);
  b = use_pct(1);
  c = use_pct(2);
  d = use_pct(3);
  e = use_pct(4);
  if a == 1042 && b == -999 && c == -999 && d == -999 && e == 1000 then 1 else 0
}}
"#
    );
    let unit = compile_source_with_mode(
        "ffi_pct.zed",
        &zed_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "unexpected errors: {:?}",
        unit.diagnostics
    );

    // Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB, 0 compiler symbols, live_objects == 0)!
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, "int:1");
    assert_eq!(jit_out.live_objects, 0);

    let bin_path = tmp.path().join("ffi_pct_bin");
    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.strip = true;
    let _build = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&bin_path)?;
    assert!((elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    let aot_run = Command::new(&bin_path).output()?;
    assert!(aot_run.status.success());
    let aot_out = String::from_utf8_lossy(&aot_run.stdout);
    assert!(
        aot_out.trim() == "1" || aot_out.trim() == "int:1",
        "unexpected AOT output: {aot_out}"
    );

    // Negative control A: bare refined @foreign return WITHOUT failure atom MUST fail compile!
    let bad_no_atom = format!(
        "@foreign(\"{so_str}\", \"c_get_percent\")\nget_pct: (mode: i32) -> int[0..=100];\nmain() -> int = 0;\n"
    );
    let u_bad1 = compile_source_with_mode(
        "bad_no_atom.zed",
        &bad_no_atom,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        u_bad1.has_errors(),
        "bare @foreign return refinement without failure atom MUST be rejected"
    );

    // Negative control B: empty/inverted range int[10..=0] | #ffiRangeError MUST fail compile!
    let bad_empty = format!(
        "@foreign(\"{so_str}\", \"c_get_percent\")\nget_pct: (mode: i32) -> int[10..=0] | #ffiRangeError;\nmain() -> int = 0;\n"
    );
    let u_bad2 = compile_source_with_mode(
        "bad_empty.zed",
        &bad_empty,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(u_bad2.has_errors(), "empty @foreign range MUST be rejected");

    // `zedc abi bindings` C11 + Python ctypes validation!
    let export_src = r#"
struct Vec2 { x: f64, y: f64 }
@export("c")
add_i64(a: i64, b: i64) -> i64 = a + b;
@export("c")
dot2(u: Vec2, v: Vec2) -> f64 = u.x * v.x + u.y * v.y;
"#;
    let c_hdr = zedc::bench_emit_abi_bindings(export_src, "demo_math", "c")?;
    assert!(c_hdr.contains("static_assert"));
    assert!(c_hdr.contains("demo_math_check_abi"));
    assert!(c_hdr.contains("add_i64_call"));
    // Compile-check generated C11 header with real `cc -std=c11 -fsyntax-only -Wall -Wextra -Werror`!
    let h_path = tmp.path().join("demo_math.h");
    let c_chk = tmp.path().join("check_hdr.c");
    fs::write(&h_path, &c_hdr)?;
    fs::write(
        &c_chk,
        "#include \"demo_math.h\"\nint main(void) { return 0; }\n",
    )?;
    let cc_chk = Command::new("cc")
        .args(["-std=c11", "-fsyntax-only", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_chk)
        .output()?;
    assert!(
        cc_chk.status.success(),
        "C11 bindings header failed cc -std=c11:\n{}\n--- HEADER ---\n{c_hdr}",
        String::from_utf8_lossy(&cc_chk.stderr)
    );

    let py_mod = zedc::bench_emit_abi_bindings(export_src, "demo_math", "python")?;
    assert!(py_mod.contains("import ctypes"));
    assert!(py_mod.contains("ABI_HASH"));
    assert!(py_mod.contains("class ZedAbiError"));
    assert!(py_mod.contains("assert ctypes.sizeof("));
    assert!(py_mod.contains("def add_i64("));
    assert!(py_mod.contains("def dot2("));
    Ok(())
}

#[test]
fn feature5_relevant_laws_and_doc_trust_boundary_box() -> TestRes {
    let src = r#"//! Security-sensitive demo module.
interface Monoid {
  combine: (int, int) -> int,
  law assoc(a: int, b: int, c: int) = a + (b + c) == (a + b) + c
}
@foreign("libm.so.6", "cos")
c_cos: (x: f64) -> f64;

/// Constant-time mixer.
@cryptosafe
ct_mix(a: int[0..=255], b: int[0..=255]) -> int[0..=510] = a + b;

/// Fallible I/O entry.
run_io(m: MainArgs, x: int[0..=10]) -> int | #divByZero {
  m.stdout <- "ok";
  y = c_cos(1.0);
  if y > 0.0 then x else #divByZero
}
"#;
    // relevant_laws on @cryptosafe refined function
    let r_ct = query_relevant_laws("sec.zed", src, "ct_mix", SyntaxMode::DotAssign)?;
    let cats: BTreeSet<LawCategory> = r_ct.laws.iter().map(|l| l.category).collect();
    assert!(cats.contains(&LawCategory::Algebraic), "{r_ct:?}");
    assert!(cats.contains(&LawCategory::Refinement), "{r_ct:?}");
    assert!(cats.contains(&LawCategory::Security), "{r_ct:?}");
    assert!(render_relevant_laws(&r_ct, true).contains("ConstantTimeExecution"));
    assert!(render_relevant_laws(&r_ct, false).contains("ReturnDomainGuarantee"));

    // relevant_laws on interface and standalone expression
    let r_if = query_relevant_laws("sec.zed", src, "Monoid", SyntaxMode::DotAssign)?;
    assert!(r_if.laws.iter().any(|l| l.name == "assoc"));
    let r_expr = query_relevant_laws("sec.zed", src, "(a + b) * 2", SyntaxMode::DotAssign)?;
    assert_eq!(r_expr.target_kind, "expr");
    assert!(r_expr.laws.iter().any(|l| l.name == "AddCommutative"));
    assert!(r_expr.laws.iter().any(|l| l.name == "MulCommutative"));

    // Doc Trust-Boundary Summary Box (HTML + Markdown)
    let dm = extract_doc_module_source("pkg", "sec", "sec.zed", src, DocSiteConfig::default())?;
    assert!(dm.trust_boundary.cryptosafe);
    assert!(
        dm.trust_boundary
            .required_ports
            .contains(&"Stdio".to_owned())
    );
    assert!(
        dm.trust_boundary
            .foreign_boundaries
            .iter()
            .any(|s| s.contains("cos"))
    );
    assert!(
        dm.trust_boundary
            .unhandled_failure_atoms
            .iter()
            .any(|a| a.contains("divByZero"))
    );

    let md = render_module_markdown(&dm);
    assert!(md.contains("> **Trust-Boundary Summary (module)**"));
    assert!(md.contains("> **Trust-Boundary Summary (ct_mix)**"));
    assert!(md.contains("`@cryptosafe`"));

    let tmp = TempDirGuard::new("doc_tb")?;
    let ws = zed_driver::DocWorkspace::from_modules(vec![dm]);
    let site_dir = tmp.path().join("site");
    let rep = build_doc_site_from_workspace(&ws, &site_dir, DocSiteConfig::default())?;
    assert!(rep.files_written.len() >= 4);
    let page = fs::read_to_string(site_dir.join("modules/pkg/sec.html"))?;
    assert!(page.contains("class=\"trust-boundary-box\""));
    assert!(page.contains("Trust-Boundary Summary (module)"));
    assert!(page.contains("Trust-Boundary Summary (ct_mix)"));
    assert!(page.contains("Trust-Boundary Summary (run_io)"));
    Ok(())
}

#[test]
fn feature6_cursor_traversal_4way_parity_and_black_box_isolation() -> TestRes {
    // 1. Prelude Cursor 4-way differential parity (< 1 MB stripped AOT ELF, live_objects == 0)!
    let cursor_prog = r#"
main() -> int {
  n0 = CursorNode(kind: "module", name: "api", summary: "pub", parent: -1, children: [1, 2]);
  n1 = CursorNode(kind: "fn", name: "add", summary: "-> int", parent: 0, children: []);
  n2 = CursorNode(kind: "fn", name: "mul", summary: "-> int", parent: 0, children: []);
  c0 = cursor_new([n0, n1, n2]) else #emptyCursor -> Cursor(nodes: [], pos: 0);
  c1 = cursor_enter_named(c0, "add") else #notFound -> c0;
  c2 = cursor_next_sibling(c1) else #noSibling -> c0;
  c3 = cursor_prev_sibling(c2) else #noSibling -> c0;
  c4 = cursor_parent(c3) else #atRoot -> c1;
  ok = cursor_kind(c0) == "module"
    && cursor_child_count(c0) == 2
    && cursor_name(c1) == "add"
    && cursor_depth(c1) == 1
    && cursor_name(c2) == "mul"
    && cursor_name(c3) == "add"
    && cursor_name(c4) == "api"
    && cursor_depth(c4) == 0;
  if ok then 1 else 0
}
"#;
    let oracle = OracleConfig::default();
    let orep = verify_differential_with_mode(
        "prelude_cursor",
        cursor_prog,
        &oracle,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(orep.kernel_canonical, "int:1");
    assert_eq!(orep.kernel_canonical, orep.jit_pre_pe_canonical);
    assert_eq!(orep.jit_pre_pe_canonical, orep.jit_post_pe_canonical);
    assert_eq!(orep.jit_post_pe_canonical, orep.aot_canonical);
    assert!(orep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2. Rust AstCursor + ValueCursor hide private `local` decls & redacted fields!
    let mod_src = r#"
local secret_key = 999;
local secret_helper(x: int) -> int = x * 7;
struct Vault { public_id: int, local pin: int }
pub_api(x: int) -> int = secret_helper(x) + 1;
"#;
    let cur = AstCursor::from_source(mod_src, SyntaxMode::DotAssign)?;
    assert!(cur.enter_named("secret_helper").is_none());
    assert!(cur.enter_named("secret_key").is_none());
    let pub_fn = cur.enter_named("pub_api").ok_or("missing pub_api")?;
    assert_eq!(pub_fn.current().kind, "fn");
    assert_eq!(pub_fn.path(), vec!["root", "pub_api"]);
    let vault = cur.enter_named("Vault").ok_or("missing Vault")?;
    assert!(vault.enter_named("public_id").is_some());
    assert!(
        vault.enter_named("pin").is_none(),
        "local struct field must not leak"
    );
    assert!(cur.to_json().contains("\"schema\":\"zedc.cursor.v1\""));

    let mut interner = Interner::new();
    let k_pub = interner.intern("public_id");
    let k_priv = interner.intern("pin");
    let mut rec = std::collections::BTreeMap::new();
    rec.insert(k_pub, Value::Int(Int::from(7)));
    rec.insert(k_priv, Value::Int(Int::from(1234)));
    let vc =
        ValueCursor::with_redacted_fields(Value::Record(rec), BTreeSet::from(["pin".to_owned()]));
    assert_eq!(vc.visible_fields(&interner), vec!["public_id".to_owned()]);
    assert!(vc.enter_field(&interner, "pin").is_none());
    let f_pub = vc
        .enter_field(&interner, "public_id")
        .ok_or("missing public_id")?;
    assert_eq!(f_pub.current(&interner), Some(&Value::Int(Int::from(7))));
    assert!(f_pub.parent().is_some());

    // 3. `--black-box` test isolation positive & negative controls!
    let clean_src = r#"
local secret_fn(x: int) -> int = x * 3;
public_fn(x: int) -> int = secret_fn(x) + 1 test { 4 -> 13 }
test_clean() -> bool {
  local_var = public_fn(4);
  local_var == 13
}
"#;
    let clean_unit = compile_source_with_mode(
        "clean.zed",
        clean_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let clean_bb = check_black_box_unit(&clean_unit, clean_src.len());
    assert!(clean_bb.passed, "clean black-box failed: {clean_bb:?}");

    let leaky_src = r#"
local secret_fn(x: int) -> int = x * 3 test { 2 -> 6 }
public_fn(x: int) -> int = secret_fn(x) + 1;
test_leaky() -> bool = secret_fn(2) == 6;
"#;
    let leaky_unit = compile_source_with_mode(
        "leaky.zed",
        leaky_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let leaky_bb = check_black_box_unit(&leaky_unit, leaky_src.len());
    assert!(!leaky_bb.passed);
    assert!(leaky_bb.violations.len() >= 2, "{leaky_bb:?}");
    assert!(render_black_box_report(&leaky_bb, true).contains("E_BLACK_BOX_PRIVATE_ACCESS"));
    assert!(render_black_box_report(&leaky_bb, false).contains("E_BLACK_BOX_PRIVATE_ACCESS"));
    Ok(())
}

#[test]
fn feature7_selfhost_cli_and_tooling_hygiene_docs_and_4way_parity() -> TestRes {
    let root = repo_root();
    let selfhost = root.join("zed/selfhost");
    let new_files = [
        "cli/gardel_dispatch.zed",
        "tooling/compat_classifier.zed",
        "tooling/mutation_driver.zed",
        "tooling/trace_verifier.zed",
        "tooling/bindings_gen.zed",
        "tooling/doc_trust_box.zed",
        "tooling/black_box_cursor.zed",
    ];
    for rel in new_files {
        let path = selfhost.join(rel);
        let src = fs::read_to_string(&path)?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".concat("), "{rel}: forbidden .concat(");
        for line in src.lines() {
            assert!(line.chars().count() <= 110, "{rel}: >110 cols: {line}");
        }
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut int1, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty(), "{rel}: parse errors: {:?}", p1.errors);
        let canon = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!canon.changed, "{rel}: CanonFmt(DotAssign) drift");
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(
            FileId(1),
            &canon.formatted,
            &mut int2,
            SyntaxMode::DotAssign,
        );
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("{rel}: AST drift: {e:?}"))?;
    }

    // Strict ZedDoc check over `zed/selfhost/cli/` and `zed/selfhost/tooling/`.
    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    for sub in ["cli", "tooling"] {
        let ws = extract_doc_workspace(&selfhost.join(sub), doc_cfg)?;
        let rep = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
        assert!(
            rep.errors.is_empty(),
            "{sub}: doc errors: {}",
            rep.errors
                .iter()
                .map(format_doc_issue)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }

    // Full 4-way differential parity + stripped < 1 MB AOT ELF exercising ALL 7 selfhost Gardel modules!
    let tmp = TempDirGuard::new("selfhost_4way")?;
    fs::copy(
        selfhost.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in ["cli", "tooling", "diag", "hash"] {
        copy_dir_all(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let entry_path = tmp.path().join("probe_gardel_selfhost.zed");
    let entry_src = r##"
import cli.gardel_dispatch.{parse_gardel_dispatch};
import tooling.bindings_gen.{BindingFunc, BindingStruct, emit_c11_bindings, emit_python_bindings, map_scalar_binding};
import tooling.black_box_cursor.{ModuleDeclInfo, TestRefSite, build_public_cursor, filter_black_box_violations};
import tooling.compat_classifier.{CompatRange, classify_abi_layout, classify_failure_atoms, classify_param_change, classify_port_change, classify_return_change, compat_exit_code};
import tooling.doc_trust_box.{TrustBoundaryBox, derive_relevant_laws, render_trust_box_html, render_trust_box_markdown};
import tooling.mutation_driver.{cap_mutants, effective_catch_bps, make_guard_negation_site, mutate_token, mutation_score_bps, summarize_mutants};
import tooling.trace_verifier.{TraceEvent, TraceSnapshot, compute_trace_step_hash, render_trace_event_jsonl, verify_trace_pair};

main() -> int {
  r10 = CompatRange(has_lo: true, lo: 0, has_hi: true, hi: 10, c_bytes: 0);
  r100 = CompatRange(has_lo: true, lo: 0, has_hi: true, hi: 100, c_bytes: 0);
  v_ok = classify_param_change("f", r10, r100, false);
  v_ret_ok = classify_return_change("f", r100, r10, false);
  v_brk = classify_failure_atoms("f", [], ["err"]);
  v_port = classify_port_change("f", [], ["Fs"]);
  v_abi = classify_abi_layout("Pkt", 8, 4, 16, 8);
  compat_ok = compat_exit_code([v_ok, v_ret_ok]) == 0 && compat_exit_code([v_brk, v_port, v_abi]) == 1;

  g1 = make_guard_negation_site(0, "x > 0");
  g2 = make_guard_negation_site(10, "y < 5");
  capped = cap_mutants([g1, g2], 1);
  msum = summarize_mutants([#killed, #compileRejected, #survived], 5);
  mut_ok = capped.len == 1
    && msum.truncated
    && msum.compile_rejected == 1
    && mutation_score_bps(msum) == 5000
    && effective_catch_bps(msum) == 6666
    && match mutate_token("*") { "+" -> true, _ -> false };

  sh = compute_trace_step_hash("gen", 0, "Stdio", "stdout.write", "6f6b");
  ev = TraceEvent(seq: 0, port: "Stdio", op: "stdout.write", detail: "6f6b", step_hash: sh);
  snap1 = TraceSnapshot(return_canonical: "int:1", stdout_hex: "6f6b", stderr_hex: "", live_objects: 0, merkle_root: sh, events: [ev]);
  snap2 = TraceSnapshot(return_canonical: "int:2", stdout_hex: "6f6b", stderr_hex: "", live_objects: 0, merkle_root: sh, events: [ev]);
  tr_ok = verify_trace_pair(snap1, snap1).matched
    && !verify_trace_pair(snap1, snap2).matched
    && render_trace_event_jsonl(ev).len > 20;

  p = map_scalar_binding("x", "i64");
  st = BindingStruct(name: "Pt", size: 8, align: 8, fields: [p]);
  fn_b = BindingFunc(zed_name: "id", c_symbol: "demo_id", params: [p], ret_c_type: "int64_t", ret_ctypes: "ctypes.c_int64", ret_py_hint: "int");
  bind_ok = emit_c11_bindings("demo", "abcd", [st], [fn_b]).len > 40
    && emit_python_bindings("demo", "abcd", [st], [fn_b]).len > 40;

  tb = TrustBoundaryBox(required_ports: ["Stdio"], foreign_boundaries: ["libm::cos"], cryptosafe: true, unhandled_failure_atoms: ["#err"]);
  laws = derive_relevant_laws(tb, true, true, true);
  doc_ok = render_trust_box_html("m", tb).len > 40
    && render_trust_box_markdown("m", tb).len > 40
    && laws.len >= 6;

  cur = build_public_cursor("m", [
    ModuleDeclInfo(kind: "fn", name: "pub_f", summary: "-> int", is_local: false),
    ModuleDeclInfo(kind: "fn", name: "priv_f", summary: "-> int", is_local: true),
  ]);
  bb_errs = filter_black_box_violations(["priv_f"], [
    TestRefSite(test_name: "t1", target_symbol: "pub_f", line: 1),
    TestRefSite(test_name: "t2", target_symbol: "priv_f", line: 2),
  ]);
  bb_ok = cursor_child_count(cur) == 1 && bb_errs.len == 1;

  cli_ok = match parse_gardel_dispatch(["diff", "--compat", "a.zed", "b.zed", "--json"]) {
    #diffCompat(_, _, true) -> true,
    _ -> false,
  } && match parse_gardel_dispatch(["abi", "bindings", "a.zed", "--lang", "python"]) {
    #abiBindings(_, #python) -> true,
    _ -> false,
  };

  if compat_ok && mut_ok && tr_ok && bind_ok && doc_ok && bb_ok && cli_ok then 1 else 0
}
"##;
    fs::write(&entry_path, entry_src)?;
    let loaded = load_workspace_from_file(
        &entry_path,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    let linked = link_workspace_to_source(&loaded);
    let oracle = OracleConfig::default();
    let rep = verify_differential_with_mode(
        "gardel_selfhost_4way",
        &linked,
        &oracle,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

fn copy_dir_all(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let target = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_dir_all(&p, &target)?;
        } else {
            fs::copy(&p, &target)?;
        }
    }
    Ok(())
}
