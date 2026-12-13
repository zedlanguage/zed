//! Adversarial regression tests for Step 6 Gardel Tier-A Tooling, Trust Box, and selfhost parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::gardel::black_box::{
    BlackBoxReport, check_black_box_unit, render_black_box_report,
};
use zed_driver::gardel::compat_diff::diff_compat_sources;
use zed_driver::gardel::trace_replay::{CanonicalTrace, TraceEventRecord, compute_trace_digest};
use zed_driver::{
    CompileConfig, DocSiteConfig, PackageConfig, RunConfig, SyntaxMode, compile_source,
    decode_and_verify_trace_jsonl, encode_trace_jsonl, extract_doc_workspace, run_workspace_jit,
};
use zed_rt::ReplayLog;
use zed_rt::replay::ReplayMerkleChain;

type TestRes = Result<(), Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn eval_selfhost(tag: &str, mod_dir: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!(
        "zed_step6_audit_{}_{}_{}",
        std::process::id(),
        seq,
        tag
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let src_dir = repo().join(mod_dir);
    for ent in fs::read_dir(&src_dir)? {
        let p = ent?.path();
        if p.extension().and_then(|e| e.to_str()) == Some("zed")
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.join(name))?;
        }
    }
    fs::write(
        tmp.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let entry = tmp.join("audit_entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let out = run_workspace_jit(&entry, cfg, &RunConfig::default(), None)?;
    let _ = fs::remove_dir_all(&tmp);
    assert_eq!(out.live_objects, 0, "Perceus RC leak in {tag}");
    Ok(out.surface)
}

/// G1: Unevaluable range bounds must not silently widen to `±∞` (Compatible).
#[test]
fn g01_compat_diff_unevaluable_range_bound_is_breaking() -> TestRes {
    let old = "MAX = 5;\nf(x: int[0..=10]) -> int = x;\n";
    let new = "MAX = 5;\nf(x: int[0..=MAX]) -> int = x;\n";
    let rep = diff_compat_sources("old", old, "new", new, SyntaxMode::DotAssign)?;
    assert!(
        !rep.compatible,
        "unevaluable bound MAX must not silently widen to unbounded: {rep:?}"
    );
    Ok(())
}

/// G2: `c_abi_layout` must not ignore union atoms on 1-value unions (`i32` -> `i32 | #err`).
#[test]
fn g02_compat_diff_c_abi_layout_flags_single_value_union_with_atom() -> TestRes {
    let old = "@export(\"c\")\nf(x: i32) -> i32 = x;\n";
    let new = "@export(\"c\")\nf(x: i32 | #err) -> i32 = 0;\n";
    let rep = diff_compat_sources("old", old, "new", new, SyntaxMode::DotAssign)?;
    assert!(
        !rep.compatible,
        "adding #err tag to @export(\"c\") param must be Breaking abi-layout-drift: {rep:?}"
    );
    assert!(
        rep.changes.iter().any(|c| c.reason.contains("abi-layout")),
        "expected abi-layout-drift reason: {rep:?}"
    );
    Ok(())
}

/// G3: Removing a default value from an existing param or struct field is Breaking.
#[test]
fn g03_compat_diff_removing_default_param_or_field_is_breaking() -> TestRes {
    let old_fn = "f(x: int, y: int = 0) -> int = x + y;\n";
    let new_fn = "f(x: int, y: int) -> int = x + y;\n";
    let rep_fn = diff_compat_sources("old", old_fn, "new", new_fn, SyntaxMode::DotAssign)?;
    assert!(
        !rep_fn.compatible,
        "removing param default must be Breaking: {rep_fn:?}"
    );

    let old_st = "struct S { a: int = 1 }\n";
    let new_st = "struct S { a: int }\n";
    let rep_st = diff_compat_sources("old", old_st, "new", new_st, SyntaxMode::DotAssign)?;
    assert!(
        !rep_st.compatible,
        "removing struct field default must be Breaking: {rep_st:?}"
    );
    Ok(())
}

/// G4: Narrowing a public struct field type is Breaking (fields are invariant).
#[test]
fn g04_compat_diff_narrowing_public_struct_field_is_breaking() -> TestRes {
    let old = "struct Box { x: int }\n";
    let new = "struct Box { x: int[0..=10] }\n";
    let rep = diff_compat_sources("old", old, "new", new, SyntaxMode::DotAssign)?;
    assert!(
        !rep.compatible,
        "narrowing public struct field must be Breaking: {rep:?}"
    );
    Ok(())
}

/// G5: `compute_struct_layouts` must resolve nested structs regardless of alphabetical order.
#[test]
fn g05_compat_diff_nested_struct_layout_alpha_before_beta() -> TestRes {
    let old = "@foreign struct Alpha { b: Beta }\n@foreign struct Beta { x: i32 }\n";
    let new = "@foreign struct Alpha { b: Beta }\n@foreign struct Beta { x: i64 }\n";
    let rep = diff_compat_sources("old", old, "new", new, SyntaxMode::DotAssign)?;
    assert!(
        rep.changes
            .iter()
            .any(|c| c.name == "Alpha" && c.reason.contains("abi-layout")),
        "expected abi-layout-drift on Alpha when nested Beta grows: {rep:?}"
    );
    Ok(())
}

/// G6: `trace_replay_codec` must round-trip `\b`/`\f`/`\u001b` escapes and reject tampered fields.
#[test]
fn g06_trace_replay_control_escapes_and_tampered_frame_rejection() -> TestRes {
    let log = ReplayLog::new();
    let chain = ReplayMerkleChain::build(&log, None);
    let mut trace = CanonicalTrace {
        source_hash: "0".repeat(64),
        initial_monotonic_ns: None,
        return_surface: "\"ok\x08\x0c\x1b\"".to_owned(),
        return_canonical: "1".to_owned(),
        stdout: Vec::new(),
        stderr: Vec::new(),
        live_objects: 0,
        merkle_root: zed_rt::ffi_handle::digest_to_hex(&chain.merkle_root),
        chain_tip: zed_rt::ffi_handle::digest_to_hex(&chain.chain_tip),
        replay_log_v3: log.encode_v3(),
        events: Vec::<TraceEventRecord>::new(),
        trace_digest: String::new(),
    };
    trace.trace_digest = compute_trace_digest(&trace);
    let jsonl = encode_trace_jsonl(&trace);
    let (decoded, _) = decode_and_verify_trace_jsonl(&jsonl)?;
    assert_eq!(decoded.return_surface, trace.return_surface);

    // Tamper event_count in header -> must fail closed.
    let tampered = jsonl.replacen("\"event_count\":0", "\"event_count\":999", 1);
    assert!(
        decode_and_verify_trace_jsonl(&tampered).is_err(),
        "tampered header event_count must be rejected"
    );

    // Tamper live_objects in header -> must fail closed.
    let tampered_lo = jsonl.replacen("\"live_objects\":0", "\"live_objects\":\"corrupt\"", 1);
    assert!(
        decode_and_verify_trace_jsonl(&tampered_lo).is_err(),
        "tampered header live_objects must be rejected"
    );
    Ok(())
}

/// G7: `black_box` must allow public overloads, public fields on distinct structs, and print `"passed"`.
#[test]
fn g07_black_box_public_overload_field_and_passed_text() -> TestRes {
    let src = "foo(x: int) -> int = x;\nlocal foo(x: Utf8String) -> int = 0;\n\
               struct Secret { local id: int }\nstruct Public { id: int }\n\
               test_ok() -> int = foo(1) + Public(id: 2).id;\n";
    let unit = compile_source("test.zed", src, CompileConfig::default())?;
    let rep = check_black_box_unit(&unit, src.len());
    assert!(
        rep.passed,
        "public overload and public field on Public must pass: {rep:?}"
    );
    let plain = render_black_box_report(
        &BlackBoxReport {
            passed: true,
            violations: Vec::new(),
        },
        false,
    );
    assert!(
        plain.contains("passed") && !plain.contains("failed"),
        "passing plain report must say passed, got: {plain}"
    );
    Ok(())
}

/// G8: Trust-box must not duplicate `@foreign` struct labels, and selfhost HTML must escape XSS.
#[test]
fn g08_trust_box_dedup_and_selfhost_html_escape_and_parity() -> TestRes {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!("zed_tb_audit_{}_{}", std::process::id(), seq));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let entry = tmp.join("m.zed");
    fs::write(
        &entry,
        "@foreign(\"libc\", \"Point\") struct Point { x: i32 }\n",
    )?;
    let site = extract_doc_workspace(&entry, DocSiteConfig::default())?;
    let _ = fs::remove_dir_all(&tmp);
    let item = site.modules[0]
        .items
        .iter()
        .find(|it| it.name == "Point")
        .expect("Point");
    assert_eq!(
        item.trust_boundary.foreign_boundaries.len(),
        1,
        "duplicate @foreign struct labels: {:?}",
        item.trust_boundary.foreign_boundaries
    );

    let sh_html = eval_selfhost(
        "trust_xss",
        "zed/selfhost/tooling",
        r#"
import doc_trust_box.{TrustBoundaryBox, render_trust_box_html};
main() -> Utf8String {
  tb = TrustBoundaryBox(
    required_ports: [],
    foreign_boundaries: ["<img src=x>"],
    cryptosafe: false,
    unhandled_failure_atoms: [],
  );
  render_trust_box_html("<script>alert(1)</script>", tb)
}
"#,
    )?;
    assert!(
        !sh_html.contains("<script>") && sh_html.contains("&lt;script&gt;"),
        "selfhost render_trust_box_html must escape HTML: {sh_html}"
    );

    let sh_laws = {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let tmp =
            std::env::temp_dir().join(format!("zed_laws_audit_{}_{}", std::process::id(), seq));
        let _ = fs::remove_dir_all(&tmp);
        let gdir = tmp.join("driver").join("gardel");
        fs::create_dir_all(&gdir)?;
        fs::create_dir_all(tmp.join("diag"))?;
        fs::copy(
            repo().join("zed/selfhost/diag/text_util.zed"),
            tmp.join("diag/text_util.zed"),
        )?;
        for ent in fs::read_dir(repo().join("zed/selfhost/driver/gardel"))? {
            let p = ent?.path();
            if p.extension().and_then(|e| e.to_str()) == Some("zed")
                && let Some(name) = p.file_name()
            {
                fs::copy(&p, gdir.join(name))?;
            }
        }
        fs::write(
            tmp.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let entry = tmp.join("audit_entry.zed");
        fs::write(
            &entry,
            "import driver.gardel.relevant_laws_scan.{laws_for_binop};\n             main() -> int = laws_for_binop(\"&&\").len;\n",
        )?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let out = run_workspace_jit(&entry, cfg, &RunConfig::default(), None)?;
        let _ = fs::remove_dir_all(&tmp);
        assert_eq!(out.live_objects, 0, "Perceus RC leak in laws_bool");
        out.surface
    };
    assert_ne!(
        sh_laws, "0",
        "selfhost laws_for_binop(\"&&\") must be non-empty"
    );
    Ok(())
}
