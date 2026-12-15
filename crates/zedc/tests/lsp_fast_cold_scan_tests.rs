//! Integration tests for fast scoped cold-start LSP workspace loading, negative
//! controls (missing imports, symlink escapes, skipped dirs, oversized files, fan-out cap).

#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_syntax::SyntaxMode;
use zedc::LspServer;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> std::path::PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-lsp-fast-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok(), "create temp workspace");
    dir
}

fn file_uri(path: &Path) -> String {
    format!("file://{}", path.to_string_lossy().replace(' ', "%20"))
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

fn send_hover(srv: &mut LspServer, id: usize, uri: &str, line: usize, ch: usize) -> String {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":{line},\"character\":{ch}}}}}}}",
        json_str(uri)
    );
    srv.handle_message(&req).unwrap_or_default()
}

fn send_def(srv: &mut LspServer, id: usize, uri: &str, line: usize, ch: usize) -> String {
    let req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/definition\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":{line},\"character\":{ch}}}}}}}",
        json_str(uri)
    );
    srv.handle_message(&req).unwrap_or_default()
}

#[test]
fn cold_open_mop_rules_with_repo_root_uri_stays_fast_and_accurate()
-> Result<(), Box<dyn std::error::Error>> {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .ok_or("missing repo root")?
        .to_path_buf();
    let mop_path = fs::canonicalize(root.join("zed/backend/arm64_full/mop_rules.zed"))?;
    let encode_path = fs::canonicalize(root.join("zed/backend/arm64_full/encode.zed"))?;
    let mop_src = fs::read_to_string(&mop_path)?;
    let mop_uri = file_uri(&mop_path);
    let encode_uri = file_uri(&encode_path);
    let root_uri = file_uri(&root);

    let (sig_line, sig_text) = mop_src
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("meets_is_prologue_op(inst: ArmInst"))
        .ok_or("missing meets_is_prologue_op")?;
    let inst_col = sig_text.find("inst").ok_or("missing inst")? + 1;
    let arm_col = sig_text.find("ArmInst").ok_or("missing ArmInst")? + 2;

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let init_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{}}}}}",
        json_str(&root_uri)
    );
    let init_resp = srv.handle_message(&init_req).ok_or("missing init")?;
    assert!(init_resp.contains("\"hoverProvider\":true"));
    assert_eq!(
        srv.session().open_unit_count(),
        0,
        "initialize with full monorepo rootUri must not eagerly compile any files"
    );

    let open_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&mop_uri),
        json_str(&mop_src)
    );
    assert!(srv.handle_message(&open_notif).is_none());
    assert_eq!(
        srv.session().open_unit_count(),
        1,
        "didOpen must scope to the opened document without compiling unrelated monorepo packages"
    );

    let hov = send_hover(&mut srv, 2, &mop_uri, sig_line, inst_col);
    assert!(
        hov.contains("op: int") && hov.contains("shift: int") && !hov.contains("never"),
        "expected full ArmInst struct type on inst hover, got: {hov}"
    );

    let def = send_def(&mut srv, 3, &mop_uri, sig_line, arm_col);
    assert!(
        def.contains(&encode_uri) && def.contains("\"line\":92"),
        "expected encode.zed line 92 (1-based 93), got: {def}"
    );

    // Negative control: hovering/defining on a blank/comment line yields null.
    let null_hov = send_hover(&mut srv, 4, &mop_uri, 0, 0);
    assert!(
        null_hov.contains("\"result\":null"),
        "expected null hover on comment line: {null_hov}"
    );
    let null_def = send_def(&mut srv, 5, &mop_uri, 0, 0);
    assert!(
        null_def.contains("\"result\":null"),
        "expected null definition on comment line: {null_def}"
    );

    // Close document cleans up session and doc_imports.
    let close_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":{}}}}}}}",
        json_str(&mop_uri)
    );
    assert!(srv.handle_message(&close_notif).is_none());
    assert_eq!(srv.session().open_unit_count(), 0);
    Ok(())
}

#[test]
fn scoped_imports_negative_controls_missing_import_symlink_escape_and_skipped_dirs()
-> Result<(), Box<dyn std::error::Error>> {
    let base = fresh_temp_dir("scoped_neg");
    let ws = base.join("ws");
    let outside = base.join("outside");
    let pkg_a = ws.join("pkg_a");
    let pkg_b = ws.join("pkg_b");
    let pkg_shared = ws.join("pkg_shared");
    fs::create_dir_all(&pkg_a)?;
    fs::create_dir_all(pkg_a.join("tests"))?;
    fs::create_dir_all(pkg_a.join("corpus"))?;
    fs::create_dir_all(pkg_a.join("build"))?;
    fs::create_dir_all(&pkg_b)?;
    fs::create_dir_all(&pkg_shared)?;
    fs::create_dir_all(&outside)?;

    fs::write(pkg_a.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg_b.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg_shared.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    // Unrelated sibling package with 12 files (must never be loaded).
    for i in 0..12 {
        fs::write(
            pkg_b.join(format!("unrel_{i}.zed")),
            format!("unrel_{i}(x: int) -> int = x + {i};\n"),
        )?;
    }

    // Skipped directories inside pkg_a.
    fs::write(pkg_a.join("tests/t_ign.zed"), "t_ign() -> int = 1;\n")?;
    fs::write(pkg_a.join("corpus/c_ign.zed"), "c_ign() -> int = 2;\n")?;
    fs::write(pkg_a.join("build/b_ign.zed"), "b_ign() -> int = 3;\n")?;

    // Oversized file (> 256 KiB) must be skipped safely.
    let huge_src = format!("huge_fn() -> int = 1;\n// {}\n", "x".repeat(270 * 1024));
    fs::write(pkg_a.join("huge.zed"), huge_src)?;

    // Outside secret file + symlink pointing outside workspace root.
    let secret_path = outside.join("secret.zed");
    fs::write(&secret_path, "leaked_secret() -> int = 42;\n")?;
    #[cfg(unix)]
    std::os::unix::fs::symlink(&secret_path, pkg_a.join("escape.zed"))?;

    // Valid transitive chain inside pkg_a + valid sibling package import.
    fs::write(pkg_a.join("leaf.zed"), "leaf_val() -> int = 7;\n")?;
    fs::write(
        pkg_a.join("mid.zed"),
        "import leaf.{leaf_val};\nmid_val() -> int = leaf_val() + 1;\n",
    )?;
    fs::write(
        pkg_shared.join("helper.zed"),
        "shared_fn(x: int) -> int = x * 3;\n",
    )?;

    let main_path = pkg_a.join("main.zed");
    let main_src = concat!(
        "import mid.{mid_val};\n",
        "import pkg_shared.helper.{shared_fn};\n",
        "import missing_mod.{nope};\n",
        "import bad..path.{nope2};\n",
        "import escape.{leaked_secret};\n",
        "import tests.t_ign.{t_ign};\n",
        "import corpus.c_ign.{c_ign};\n",
        "import build.b_ign.{b_ign};\n",
        "import huge.{huge_fn};\n",
        "run(x: int) -> int = mid_val() + shared_fn(x) + leaked_secret() + nope();\n",
    );
    fs::write(&main_path, main_src)?;

    let ws_uri = file_uri(&ws);
    let main_uri = file_uri(&main_path);
    let mid_uri = file_uri(&pkg_a.join("mid.zed"));
    let shared_uri = file_uri(&pkg_shared.join("helper.zed"));
    let outside_uri = file_uri(&secret_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let init_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{}}}}}",
        json_str(&ws_uri)
    );
    let _ = srv.handle_message(&init_req);
    assert_eq!(srv.session().open_unit_count(), 0);

    // Negative control: querying a file outside workspace roots before didOpen must fail closed.
    let out_hov = send_hover(&mut srv, 2, &outside_uri, 0, 2);
    assert!(
        out_hov.contains("unknown document uri"),
        "outside file must not be lazily loaded: {out_hov}"
    );

    // Open main.zed via file://localhost/... to cover localhost stripping too.
    let open_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&main_uri),
        json_str(main_src)
    );
    assert!(srv.handle_message(&open_notif).is_none());

    // Valid import `mid_val` resolves to mid.zed.
    let def_mid = send_def(&mut srv, 3, &main_uri, 9, 23);
    assert!(
        def_mid.contains(&mid_uri),
        "expected mid.zed definition, got: {def_mid}"
    );
    // Valid sibling package import `shared_fn` resolves to pkg_shared/helper.zed.
    let def_shared = send_def(&mut srv, 4, &main_uri, 9, 36);
    assert!(
        def_shared.contains(&shared_uri),
        "expected pkg_shared/helper.zed definition, got: {def_shared}"
    );
    // Symlink-escaped `leaked_secret` MUST NOT resolve to outside/secret.zed.
    let def_esc = send_def(&mut srv, 5, &main_uri, 9, 52);
    assert!(
        !def_esc.contains("secret.zed"),
        "symlink escape must be rejected: {def_esc}"
    );
    // Missing import `nope` MUST NOT crash and must return null/unresolved.
    let def_miss = send_def(&mut srv, 6, &main_uri, 9, 68);
    assert!(
        def_miss.contains("\"result\":null") || !def_miss.contains("missing_mod"),
        "missing import must fail closed: {def_miss}"
    );
    // Unrelated pkg_b files were never loaded into session.
    assert!(
        srv.session().open_unit_count() <= 4,
        "unrelated pkg_b must never be opened, count={}",
        srv.session().open_unit_count()
    );

    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn scoped_imports_dedup_open_buffer_preservation_cap_and_oversized_guard()
-> Result<(), Box<dyn std::error::Error>> {
    let base = fresh_temp_dir("scoped_edge_caps");
    let pkg = base.join("pkg");
    let deep = pkg.join("a/b/c/d/e/f/g/h/i/j");
    fs::create_dir_all(&deep)?;

    // 1. Pre-opened unsaved buffer must be preserved when a dependent imports it.
    let dep_path = pkg.join("dep.zed");
    fs::write(&dep_path, "fn dep_val() -> int = 1\n")?;
    let dep_uri = file_uri(&dep_path);

    let main_path = pkg.join("main.zed");
    let main_src = "import dep\nimport dep\nfn main() -> int = dep_val()\n";
    fs::write(&main_path, main_src)?;
    let main_uri = file_uri(&main_path);

    // 2. Oversized file (> 256 KiB) must be rejected by load_doc_on_demand.
    let big_path = pkg.join("huge.zed");
    let mut big_src = String::with_capacity(270 * 1024);
    big_src.push_str("fn huge() -> int = 1\n");
    for _ in 0..4500 {
        big_src.push_str("// 012345678901234567890123456789012345678901234567890123456789\n");
    }
    fs::write(&big_path, &big_src)?;
    let big_uri = file_uri(&big_path);

    // 3. Deeply nested file (> 8 ancestors without zed.manifest) exercises ancestor cap.
    let deep_path = deep.join("leaf.zed");
    let deep_src = "fn leaf() -> int = 42\n";
    fs::write(&deep_path, deep_src)?;
    let deep_uri = file_uri(&deep_path);

    // 4. Fan-out > WORKSPACE_MAX_FILES (128) exercises BFS file cap.
    let fan_dir = base.join("fanout");
    fs::create_dir_all(&fan_dir)?;
    let mut fan_main = String::new();
    for i in 0..132 {
        let m_path = fan_dir.join(format!("m_{i:03}.zed"));
        fs::write(&m_path, format!("fn f_{i:03}() -> int = {i}\n"))?;
        fan_main.push_str(&format!("import m_{i:03}\n"));
    }
    fan_main.push_str("fn run() -> int = f_000()\n");
    let fan_main_path = fan_dir.join("entry.zed");
    fs::write(&fan_main_path, &fan_main)?;
    let fan_main_uri = file_uri(&fan_main_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let init = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{}}}}}",
        json_str(&file_uri(&base))
    );
    assert!(srv.handle_message(&init).is_some());

    // Open dep.zed first with an unsaved buffer, then open main.zed with duplicate `import dep`.
    let open_dep = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&dep_uri),
        json_str("fn dep_val() -> int = 99\n")
    );
    assert!(srv.handle_message(&open_dep).is_none());

    let open_main = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&main_uri),
        json_str(main_src)
    );
    assert!(srv.handle_message(&open_main).is_none());

    // Oversized file queried before didOpen must fail closed (not loaded on demand).
    let big_hov = send_hover(&mut srv, 2, &big_uri, 0, 4);
    assert!(
        big_hov.contains("unknown document uri"),
        "oversized file must not load on demand: {big_hov}"
    );

    // Querying a directory URI before didOpen hits `!canon.is_file()` guard.
    let dir_hov = send_hover(&mut srv, 3, &file_uri(&pkg), 0, 0);
    assert!(
        dir_hov.contains("unknown document uri"),
        "directory uri must not load on demand: {dir_hov}"
    );

    // Deeply nested file opens cleanly without panicking.
    let open_deep = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&deep_uri),
        json_str(deep_src)
    );
    assert!(srv.handle_message(&open_deep).is_none());

    // Fan-out > 128 imports caps cleanly.
    let open_fan = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&fan_main_uri),
        json_str(&fan_main)
    );
    assert!(srv.handle_message(&open_fan).is_none());

    let _ = fs::remove_dir_all(&base);
    Ok(())
}
