//! Adversarial correctness, multi-file dirty-buffer hover/F12, percent-encoded URI,
//! UTF-16/CRLF/malformed-typing, and LSP 3.17 shutdown lifecycle regression tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_syntax::SyntaxMode;
use zedc::LspServer;

type TestResult = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-lsp-audit-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn file_uri(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let mut out = String::from("file://");
    for b in raw.as_bytes() {
        match *b {
            b' ' => out.push_str("%20"),
            b'#' => out.push_str("%23"),
            b'%' => out.push_str("%25"),
            c => out.push(c as char),
        }
    }
    out
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn init_server(srv: &mut LspServer, root_uri: &str) -> TestResult {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{},\"workspaceFolders\":[{{\"uri\":{}}}]}}}}",
        json_str(root_uri),
        json_str(root_uri)
    );
    let resp = srv
        .handle_message(&req)
        .ok_or("missing initialize response")?;
    assert!(resp.contains("\"hoverProvider\":true"), "resp={resp}");
    Ok(())
}

fn did_open(srv: &mut LspServer, uri: &str, text: &str) {
    let msg = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(uri),
        json_str(text)
    );
    assert!(srv.handle_message(&msg).is_none());
}

fn did_change(srv: &mut LspServer, uri: &str, version: usize, text: &str) {
    let msg = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":{},\"version\":{version}}},\"contentChanges\":[{{\"text\":{}}}]}}}}",
        json_str(uri),
        json_str(text)
    );
    assert!(srv.handle_message(&msg).is_none());
}

fn hover(srv: &mut LspServer, id: usize, uri: &str, line: usize, ch: usize) -> String {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":{line},\"character\":{ch}}}}}}}",
        json_str(uri)
    );
    srv.handle_message(&req).unwrap_or_default()
}

fn definition(srv: &mut LspServer, id: usize, uri: &str, line: usize, ch: usize) -> String {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/definition\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":{line},\"character\":{ch}}}}}}}",
        json_str(uri)
    );
    srv.handle_message(&req).unwrap_or_default()
}

fn extract_line_field(resp: &str, section: &str) -> Option<usize> {
    let sec_pos = resp.find(section)?;
    let tail = &resp[sec_pos + section.len()..];
    let line_pos = tail.find("\"line\":")?;
    let digits = &tail[line_pos + 7..];
    let end = digits
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(digits.len());
    digits[..end].parse::<usize>().ok()
}

#[test]
fn dirty_unsaved_buffer_updates_cross_file_hover_definition_and_new_imports() -> TestResult {
    let root = fresh_temp_dir("dirty_buf")?;
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let math_path = root.join("math.zed");
    let extra_path = root.join("extra.zed");
    let main_path = root.join("main.zed");

    let math_v1 = "compute(x: int) -> int = x + 1;\n";
    let extra_src = "bonus(x: int) -> int = x + 10;\n";
    let main_v1 = "import math.{compute};\nrun(n: int) -> int = compute(n);\n";
    fs::write(&math_path, math_v1)?;
    fs::write(&extra_path, extra_src)?;
    fs::write(&main_path, main_v1)?;

    let root_uri = file_uri(&root);
    let math_uri = file_uri(&math_path);
    let extra_uri = file_uri(&extra_path);
    let main_uri = file_uri(&main_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    init_server(&mut srv, &root_uri)?;
    did_open(&mut srv, &math_uri, math_v1);
    did_open(&mut srv, &main_uri, main_v1);

    let def_v1 = definition(&mut srv, 2, &main_uri, 1, 23);
    assert!(def_v1.contains(&math_uri), "def_v1={def_v1}");
    assert_eq!(extract_line_field(&def_v1, "\"start\":"), Some(0));

    // Unsaved dirty edit in math.zed shifts `compute` down by 3 lines and changes return type.
    let math_v2 = concat!(
        "\n\n",
        "/// Live unsaved doc.\n",
        "compute(x: int) -> bool = x > 0;\n",
    );
    did_change(&mut srv, &math_uri, 2, math_v2);

    let hov_v2 = hover(&mut srv, 3, &main_uri, 1, 23);
    assert!(
        hov_v2.contains("bool"),
        "expected updated bool return type: {hov_v2}"
    );
    assert!(!hov_v2.contains("never"), "hov_v2={hov_v2}");

    let def_v2 = definition(&mut srv, 4, &main_uri, 1, 23);
    assert!(def_v2.contains(&math_uri), "def_v2={def_v2}");
    assert_eq!(extract_line_field(&def_v2, "\"start\":"), Some(3));

    // Unsaved dirty edit in main.zed adds a brand-new import `extra.{bonus}` not yet loaded.
    let main_v2 = concat!(
        "import math.{compute};\n",
        "import extra.{bonus};\n",
        "run(n: int) -> int = compute(n) + bonus(n);\n",
    );
    did_change(&mut srv, &main_uri, 2, main_v2);

    let hov_bonus = hover(&mut srv, 5, &main_uri, 2, 36);
    assert!(
        hov_bonus.contains("\"symbol\":\"bonus\"") && !hov_bonus.contains("never"),
        "hov_bonus={hov_bonus}"
    );
    let def_bonus = definition(&mut srv, 6, &main_uri, 2, 36);
    assert!(def_bonus.contains(&extra_uri), "def_bonus={def_bonus}");
    assert_eq!(extract_line_field(&def_bonus, "\"start\":"), Some(0));

    // Direct session API checks (positive + negative control).
    assert!(srv.session().unit_source(&math_uri).is_some());
    assert!(
        srv.session()
            .unit_source("file:///does/not/exist.zed")
            .is_none()
    );
    assert!(srv.session_mut().refresh_unit_overlay(&main_uri));
    assert!(
        !srv.session_mut()
            .refresh_unit_overlay("file:///missing.zed")
    );

    let _ = fs::remove_dir_all(&root);
    Ok(())
}

#[test]
fn definition_into_longer_unopened_target_file_preserves_valid_end_range() -> TestResult {
    let root = fresh_temp_dir("long_target")?;
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let lib_path = root.join("biglib.zed");
    let mut lib_src = String::new();
    for i in 0..40 {
        lib_src.push_str(&format!("pad_{i}(x: int) -> int = x + {i};\n"));
    }
    lib_src.push_str("deep_fn(a: int, b: int) -> int = a + b;\n");
    fs::write(&lib_path, &lib_src)?;

    let caller_path = root.join("caller.zed");
    let caller_src = "import biglib.{deep_fn};\nentry(n: int) -> int = deep_fn(n, 1);\n";
    fs::write(&caller_path, caller_src)?;

    let root_uri = file_uri(&root);
    let lib_uri = file_uri(&lib_path);
    let caller_uri = file_uri(&caller_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    init_server(&mut srv, &root_uri)?;
    did_open(&mut srv, &caller_uri, caller_src);

    let def = definition(&mut srv, 2, &caller_uri, 1, 25);
    assert!(def.contains(&lib_uri), "def={def}");
    let start_line = extract_line_field(&def, "\"start\":").ok_or("missing start line")?;
    let end_line = extract_line_field(&def, "\"end\":").ok_or("missing end line")?;
    assert_eq!(start_line, 40, "expected line 40 in biglib.zed: {def}");
    assert!(
        end_line >= start_line,
        "end.line ({end_line}) must never be < start.line ({start_line}): {def}"
    );

    // Also verify disk fallback when target unit is evicted from session cache.
    let _ = srv.session_mut().close_unit(&lib_uri);
    let def_disk = definition(&mut srv, 3, &caller_uri, 1, 25);
    assert!(def_disk.contains(&lib_uri), "def_disk={def_disk}");
    assert_eq!(extract_line_field(&def_disk, "\"start\":"), Some(40));

    let _ = fs::remove_dir_all(&root);
    Ok(())
}

#[test]
fn percent_encoded_hash_directory_resolves_cross_file_hover_and_definition() -> TestResult {
    let base = fresh_temp_dir("pct_hash")?;
    let root = base.join("proj#1%20dir");
    fs::create_dir_all(&root)?;
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let helper_path = root.join("helper.zed");
    let main_path = root.join("main.zed");
    fs::write(&helper_path, "triple(x: int) -> int = x * 3;\n")?;
    let main_src = "import helper.{triple};\ngo(v: int) -> int = triple(v);\n";
    fs::write(&main_path, main_src)?;

    let root_uri = file_uri(&root);
    let helper_uri = file_uri(&helper_path);
    let main_uri = file_uri(&main_path);
    assert!(root_uri.contains("%23"), "root_uri={root_uri}");

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    init_server(&mut srv, &root_uri)?;
    did_open(&mut srv, &main_uri, main_src);

    let hov = hover(&mut srv, 2, &main_uri, 1, 22);
    assert!(
        hov.contains("\"symbol\":\"triple\"") && !hov.contains("never"),
        "hov={hov}"
    );
    let def = definition(&mut srv, 3, &main_uri, 1, 22);
    assert!(def.contains(&helper_uri), "def={def}");

    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn lsp_shutdown_lifecycle_rejects_post_shutdown_requests_and_ignores_notifications() -> TestResult {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let init = srv
        .handle_message("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}")
        .ok_or("missing init response")?;
    assert!(init.contains("\"capabilities\""));

    let shut = srv
        .handle_message("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}")
        .ok_or("missing shutdown response")?;
    assert!(shut.contains("\"result\":null"), "shut={shut}");

    // Negative control: any request after shutdown must return JSON-RPC -32600.
    let after = srv
        .handle_message(
            "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file:///a.zed\"},\"position\":{\"line\":0,\"character\":0}}}",
        )
        .ok_or("missing -32600 response")?;
    assert!(after.contains("-32600"), "after={after}");
    assert!(after.contains("shutting down"), "after={after}");

    // Non-exit notification after shutdown must be ignored silently.
    let notif = srv.handle_message(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{\"textDocument\":{\"uri\":\"file:///a.zed\"}}}",
    );
    assert!(notif.is_none());

    // `exit` notification transitions server to exited cleanly.
    assert!(
        srv.handle_message("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}")
            .is_none()
    );
    Ok(())
}

#[test]
fn utf16_emoji_crlf_and_malformed_typing_never_panic() {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let _ = srv
        .handle_message("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}");
    let uri = "file:///emoji_crlf.zed";
    let src = "// 😀🚀 multi-byte\r\nadd(x: int) -> int = x + 1;\r\nbroken(a: int) -> ";
    did_open(&mut srv, uri, src);

    let hov = hover(&mut srv, 2, uri, 1, 1);
    assert!(hov.contains("\"id\":2"), "hov={hov}");
    let def = definition(&mut srv, 3, uri, 2, 3);
    assert!(def.contains("\"id\":3"), "def={def}");

    // Incomplete typing mid-expression must not panic.
    let partial = "// 😀\r\nadd(x: int) -> int = x + ;\r\n";
    did_change(&mut srv, uri, 2, partial);
    let hov2 = hover(&mut srv, 4, uri, 1, 1);
    assert!(hov2.contains("\"id\":4"), "hov2={hov2}");
}

#[test]
fn real_mop_verify_tree_hover_and_definition_resolve_arminst() -> TestResult {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or("missing repo root")?;
    let mop_rules_path = repo_root.join("zed/backend/arm64_full/mop_rules.zed");
    let a64_path = repo_root.join("zed/backend/mop_verify/a64.zed");
    assert!(
        mop_rules_path.exists(),
        "missing {}",
        mop_rules_path.display()
    );
    assert!(a64_path.exists(), "missing {}", a64_path.display());

    let src = fs::read_to_string(&mop_rules_path)?;
    let (line_idx, col_idx) = src
        .lines()
        .enumerate()
        .find_map(|(i, l)| l.find("inst: ArmInst").map(|c| (i, c + 6)))
        .ok_or("missing `inst: ArmInst` in mop_rules.zed")?;

    let root_uri = file_uri(repo_root);
    let rules_uri = file_uri(&mop_rules_path);
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    init_server(&mut srv, &root_uri)?;
    did_open(&mut srv, &rules_uri, &src);

    let hov = hover(&mut srv, 2, &rules_uri, line_idx, col_idx);
    assert!(hov.contains("ArmInst"), "hov={hov}");
    assert!(!hov.contains("\"inferredType\":\"never\""), "hov={hov}");

    let def = definition(&mut srv, 3, &rules_uri, line_idx, col_idx);
    assert!(
        def.contains(".zed"),
        "expected cross-file definition: {def}"
    );
    let start_line = extract_line_field(&def, "\"start\":").ok_or("missing start line")?;
    let end_line = extract_line_field(&def, "\"end\":").ok_or("missing end line")?;
    assert!(end_line >= start_line, "invalid range in {def}");
    Ok(())
}
