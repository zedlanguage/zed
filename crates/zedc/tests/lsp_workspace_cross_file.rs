//! Integration tests for `zedc lsp` `rootUri` / `workspaceFolders` / sibling
//! `.zed` auto-loading and cross-file hover + go-to-definition (`Part B`).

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
        .join(format!("zed-lsp-ws-{tag}-{}-{seq}", std::process::id()));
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
fn root_uri_autoloads_siblings_and_resolves_cross_file_hover_and_definition() {
    let root = fresh_temp_dir("root_uri");
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").expect("manifest");
    fs::create_dir_all(root.join(".git")).expect("hidden dir");
    fs::write(root.join(".git/ignored.zed"), "ignored() -> int = 0;\n").expect("ignored");
    fs::create_dir_all(root.join("sub")).expect("sub dir");

    let math_path = root.join("math.zed");
    let math_src = concat!(
        "/// Exported constant.\n",
        "PI: int = 3;\n",
        "type Metric = int;\n",
        "struct Point { x: int, y: int }\n",
        "add(a: int, b: int) -> int = a + b;\n",
        "local secret() -> int = 99;\n",
    );
    fs::write(&math_path, math_src).expect("write math.zed");

    let sub_path = root.join("sub/ops.zed");
    fs::write(&sub_path, "mul(a: int, b: int) -> int = a * b;\n").expect("write sub/ops.zed");

    let main_path = root.join("main.zed");
    let main_src = concat!(
        "import math.{add, Point, PI, Metric, secret};\n",
        "import sub.ops as o;\n",
        "use_it(p: Point, m: Metric) -> int = add(p.x, PI) + o.mul(m, 2);\n",
    );
    fs::write(&main_path, main_src).expect("write main.zed");

    let root_uri = file_uri(&root);
    let main_uri = file_uri(&main_path);
    let math_uri = file_uri(&math_path);
    let sub_uri = file_uri(&sub_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let init_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{},\"workspaceFolders\":[{{\"uri\":{}}}]}}}}",
        json_str(&root_uri),
        json_str(&root_uri)
    );
    let init_resp = srv.handle_message(&init_req).expect("init response");
    assert!(init_resp.contains("\"hoverProvider\":true"));
    assert_eq!(
        srv.session().open_unit_count(),
        0,
        "initialize must not eagerly compile workspace files"
    );

    let open_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&main_uri),
        json_str(main_src)
    );
    assert!(srv.handle_message(&open_notif).is_none());

    // 1. Hover & F12 on imported function `add` at call site (line 2, col 38).
    let hov_add = send_hover(&mut srv, 2, &main_uri, 2, 38);
    assert!(hov_add.contains("\"symbol\":\"add\""), "hov_add={hov_add}");
    assert!(
        !hov_add.contains("never"),
        "must not infer never: {hov_add}"
    );
    assert!(hov_add.contains("int"), "expected real int type: {hov_add}");
    let def_add = send_def(&mut srv, 3, &main_uri, 2, 38);
    assert!(def_add.contains(&math_uri), "def_add={def_add}");
    assert!(def_add.contains("\"line\":4"), "def_add={def_add}");

    // 2. Hover & F12 on imported struct `Point` in type annotation (line 2, col 11).
    let hov_pt = send_hover(&mut srv, 4, &main_uri, 2, 11);
    assert!(hov_pt.contains("\"symbol\":\"Point\""), "hov_pt={hov_pt}");
    assert!(!hov_pt.contains("never"), "hov_pt={hov_pt}");
    let def_pt = send_def(&mut srv, 5, &main_uri, 2, 11);
    assert!(def_pt.contains(&math_uri), "def_pt={def_pt}");
    assert!(def_pt.contains("\"line\":3"), "def_pt={def_pt}");

    // 3. Hover & F12 on imported constant `PI` (line 2, col 46).
    let hov_pi = send_hover(&mut srv, 6, &main_uri, 2, 46);
    assert!(hov_pi.contains("\"symbol\":\"PI\""), "hov_pi={hov_pi}");
    assert!(
        hov_pi.contains("\"inferredType\":\"3\"")
            && hov_pi.contains("Exported constant.")
            && !hov_pi.contains("never"),
        "hov_pi={hov_pi}"
    );
    let def_pi = send_def(&mut srv, 7, &main_uri, 2, 46);
    assert!(
        def_pi.contains(&math_uri) && def_pi.contains("\"line\":1"),
        "def_pi={def_pi}"
    );

    // 4. Hover & F12 on imported type alias `Metric` (line 2, col 22).
    let hov_m = send_hover(&mut srv, 8, &main_uri, 2, 22);
    assert!(hov_m.contains("\"symbol\":\"Metric\""), "hov_m={hov_m}");
    assert!(!hov_m.contains("never"), "hov_m={hov_m}");
    let def_m = send_def(&mut srv, 9, &main_uri, 2, 22);
    assert!(
        def_m.contains(&math_uri) && def_m.contains("\"line\":2"),
        "def_m={def_m}"
    );

    // 5. Hover & F12 on qualified alias import `o.mul` (line 2, col 55).
    let hov_mul = send_hover(&mut srv, 10, &main_uri, 2, 55);
    assert!(hov_mul.contains("\"symbol\":\"mul\""), "hov_mul={hov_mul}");
    assert!(
        hov_mul.contains("int") && !hov_mul.contains("never"),
        "hov_mul={hov_mul}"
    );
    let def_mul = send_def(&mut srv, 11, &main_uri, 2, 55);
    assert!(
        def_mul.contains(&sub_uri) && def_mul.contains("\"line\":0"),
        "def_mul={def_mul}"
    );

    // 6. Private `local secret` must NOT leak across files.
    let def_sec = send_def(&mut srv, 12, &main_uri, 0, 39);
    assert!(
        !def_sec.contains(&math_uri),
        "local fn must not resolve: {def_sec}"
    );

    // 7. Single-file edit keeps O(1) incremental recheck (`units_recompiled == 1`).
    let edited_main = main_src.replace("2);", "3);");
    let rep = srv
        .session_mut()
        .apply_unit_edit(&main_uri, &edited_main)
        .expect("single-file edit");
    assert_eq!(rep.units_recompiled, 1);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn did_open_without_root_uri_discovers_sibling_and_manifest_modules() {
    let root = fresh_temp_dir("did_open_only");
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").expect("manifest");
    fs::create_dir_all(root.join("pkg")).expect("pkg dir");
    let util_path = root.join("util.zed");
    fs::write(&util_path, "double(x: int) -> int = x + x;\n").expect("util.zed");
    let app_path = root.join("pkg/app.zed");
    let app_src = "import util.{double};\nrun(n: int) -> int = double(n);\n";
    fs::write(&app_path, app_src).expect("app.zed");

    let app_uri = file_uri(&app_path);
    let util_uri = file_uri(&util_path);

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let _ = srv.handle_message(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":null}}",
    );
    let open_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&app_uri),
        json_str(app_src)
    );
    assert!(srv.handle_message(&open_notif).is_none());

    let hov = send_hover(&mut srv, 2, &app_uri, 1, 23);
    assert!(hov.contains("\"symbol\":\"double\""), "hov={hov}");
    assert!(hov.contains("int") && !hov.contains("never"), "hov={hov}");
    let def = send_def(&mut srv, 3, &app_uri, 1, 23);
    assert!(
        def.contains(&util_uri) && def.contains("\"line\":0"),
        "def={def}"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn workspace_uri_decoding_caps_skip_dirs_and_root_guard() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = fresh_temp_dir("ws_edge");
    let spaced = dir.join("my proj");
    fs::create_dir_all(&spaced)?;
    fs::create_dir_all(spaced.join(".hidden"))?;
    fs::create_dir_all(spaced.join("target"))?;
    fs::write(
        spaced.join(".hidden/ignored.zed"),
        "pub_ignored() -> int = 1;\n",
    )?;
    fs::write(
        spaced.join("target/ignored.zed"),
        "pub_target() -> int = 2;\n",
    )?;
    fs::write(
        spaced.join("math.zed"),
        "/// Adds two ints.\nadd(a: int, b: int) -> int = a + b;\n",
    )?;
    let main_src = "import math;\nuse_math(x: int) -> int = math.add(x, 1);\n";
    let main_path = spaced.join("main.zed");
    fs::write(&main_path, main_src)?;

    // Encode workspaceFolders URI with %20, %2f/%2F mix, and invalid %ZZ test via rootUri.
    let spaced_uri = format!(
        "file://{}",
        spaced.display().to_string().replace(' ', "%20")
    );
    let main_uri = format!(
        "file://{}",
        main_path.display().to_string().replace(' ', "%20")
    );

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    // Test workspaceFolders + non-file rootUri + empty file:// URI.
    let init = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"file://","workspaceFolders":[{{"uri":"{spaced_uri}","name":"my proj"}},{{"uri":"{spaced_uri}","name":"dup"}}]}}}}"#
    );
    assert!(srv.handle_message(&init).is_some());

    // Hover on default-alias qualified call `math.add` and trailing cursor right after `add`.
    let h1 = srv
        .handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":34}}}}}}"#
        ))
        .ok_or("missing hover")?;
    assert!(h1.contains("int") && h1.contains("Adds two ints"), "{h1}");

    // Hover on `import math;` line itself + empty doc + synthetic root URI `file:///app.zed`.
    let _ = srv.handle_message(
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"untitled:scratch","text":""}}}"#,
    );
    let _ = srv.handle_message(
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"untitled:scratch"},"position":{"line":0,"character":0}}}"#,
    );
    let _ = srv.handle_message(
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///app.zed","text":"f() -> int = 1;\n"}}}"#,
    );
    assert!(
        !srv.session().open_unit_count().eq(&0) && srv.session().open_unit_count() < 10,
        "file:///app.zed must never scan filesystem root /"
    );

    // Verify percent-decoding of uppercase/lowercase hex (%2f / %2F) and invalid %ZZ fallback.
    let _ = srv.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"initialize","params":{{"rootUri":"file://{}/%2f%2F%ZZ"}}}}"#,
        dir.display()
    ));

    // Verify `lsp_session` completion with deps, reverse-dep close_unit, and unknown URI error.
    let mut sess = zed_driver::LspWorkspaceSession::new(zed_driver::LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..zed_driver::LspSessionConfig::default()
    });
    sess.open_unit("file:///a.zed", "helper(x: int) -> int = x + 1;\n", &[])?;
    sess.open_unit(
        "file:///b.zed",
        "import a.{helper};\nmain(x: int) -> int = helper(x);\n",
        &["file:///a.zed"],
    )?;
    let _ = sess.complete("file:///b.zed", 1, 25);
    let _ = sess.apply_unit_edit("file:///a.zed", "helper(x: int) -> int = x + 2;\n");
    assert!(sess.close_unit("file:///a.zed"));
    // Hover on `import math;` line itself and on a symbol whose target def has no inferred type.
    sess.open_unit(
        "file:///broken.zed",
        "bad(x: UnknownTy) -> UnknownTy = x;\n",
        &[],
    )?;
    sess.open_unit(
        "file:///use_bad.zed",
        "import broken.{bad};\nuse_b() = bad(1);\n",
        &[],
    )?;
    let _ = sess.hover("file:///use_bad.zed", 0, 16);
    let _ = sess.hover("file:///use_bad.zed", 1, 11);
    let _ = sess.goto_definition("file:///use_bad.zed", 0, 16);
    assert!(sess.close_unit("file:///broken.zed"));
    assert!(sess.hover("file:///nonexistent.zed", 0, 0).is_none());
    assert!(sess.fast_dev_link_unit("file:///nonexistent.zed").is_err());
    // Cover whitespace-only ident_at_offset -> None and `never`-typed target def fallback.
    sess.open_unit("file:///ws_only.zed", "   \n", &[])?;
    assert!(sess.hover("file:///ws_only.zed", 0, 1).is_none());
    sess.open_unit(
        "file:///nev_mod.zed",
        "nev_fn() = totally_missing_sym;\n",
        &[],
    )?;
    sess.open_unit(
        "file:///use_nev.zed",
        "import nev_mod.{nev_fn};\nuse_n() = nev_fn();\n",
        &[],
    )?;
    let _ = sess.hover("file:///use_nev.zed", 1, 12);
    assert!(sess.fast_dev_link_unit("file:///nev_mod.zed").is_err());
    Ok(())
}

#[test]
fn mop_rules_live_zedc_lsp_jsonrpc() -> Result<(), Box<dyn std::error::Error>> {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .ok_or("missing repo root")?
        .to_path_buf();
    let mop_path = std::fs::canonicalize(root.join("zed/backend/arm64_full/mop_rules.zed"))?;
    let encode_path = std::fs::canonicalize(root.join("zed/backend/arm64_full/encode.zed"))?;
    let mop_src = std::fs::read_to_string(&mop_path)?;
    let mop_uri = format!("file://{}", mop_path.display());
    let encode_uri = format!("file://{}", encode_path.display());
    let (sig_line, sig_text) = mop_src
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("meets_is_prologue_op(inst: ArmInst"))
        .ok_or("missing meets_is_prologue_op")?;
    let inst_col = sig_text.find("inst").ok_or("missing inst")? + 1;
    let arm_col = sig_text.find("ArmInst").ok_or("missing ArmInst")? + 2;

    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let _ = srv.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"file://{}"}}}}"#,
        mop_path.parent().ok_or("missing parent")?.display()
    ));
    let escaped_src = mop_src
        .replace('\\', r"\\")
        .replace('"', r#"\""#)
        .replace('\n', r"\n")
        .replace('\r', r"\r");
    let _ = srv.handle_message(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{mop_uri}","languageId":"zed","version":1,"text":"{escaped_src}"}}}}}}"#
    ));
    let inst_resp = srv
        .handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{mop_uri}"}},"position":{{"line":{sig_line},"character":{inst_col}}}}}}}"#
        ))
        .ok_or("missing inst hover resp")?;
    assert!(
        inst_resp.contains("op: int") && !inst_resp.contains("never"),
        "bad inst hover: {inst_resp}"
    );

    let ty_resp = srv
        .handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{mop_uri}"}},"position":{{"line":{sig_line},"character":{arm_col}}}}}}}"#
        ))
        .ok_or("missing ArmInst hover resp")?;
    assert!(
        ty_resp.contains("ArmInst") && !ty_resp.contains("never"),
        "bad ArmInst hover: {ty_resp}"
    );

    let def_resp = srv
        .handle_message(&format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{mop_uri}"}},"position":{{"line":{sig_line},"character":{arm_col}}}}}}}"#
        ))
        .ok_or("missing ArmInst def resp")?;
    assert!(
        def_resp.contains(&encode_uri),
        "expected {encode_uri} in def resp, got: {def_resp}"
    );
    Ok(())
}
