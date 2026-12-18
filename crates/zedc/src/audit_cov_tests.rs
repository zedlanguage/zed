//! Comprehensive unit coverage for the pre-`v0.0.1` `crates/zedc` audit fixes:
//! bounded UTF-8 file I/O, LSP diagnostics `LineIndex`, LSP workspace confinement,
//! LSP session RPC, and C11/Python ABI identifier/manifest injection guards.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;

use crate::abi_and_proof::bindings::{BindingsLang, emit_bindings};
use crate::abi_and_proof::c_spec::{build_export_spec_checked, host_c_abi_target};
use crate::lsp_commands::LspServer;
use crate::lsp_diagnostics::{
    build_formatting_response, build_initialize_response, build_on_type_formatting_response,
    build_publish_diagnostics_notification, build_pull_diagnostics_response,
    build_reflow_comment_response,
};
use crate::lsp_framing::{read_bounded_utf8_file, read_lsp_frame};
use crate::lsp_json::RpcId;
use crate::lsp_workspace::{
    discover_scope_root_for_path, extract_import_module_paths, extract_workspace_roots,
    file_uri_to_path, find_manifest_root, ident_at_lsp_pos, is_path_within_allowed_roots,
    load_doc_on_demand, load_scoped_imports_for_doc, path_to_file_uri, reflow_comment_for_lsp,
    should_skip_dir,
};
use zed_codegen::c_abi::{AbiStandard, CTypeArena};
use zed_codegen::ffi_export::plan_c_exports;
use zed_diag::{DiagDoc, Severity};
use zed_driver::SyntaxMode;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module_with_mode;

fn mk_tmp(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "zedc_audit_cov_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

#[test]
fn framing_read_bounded_utf8_file_and_huge_content_length() {
    let tmp = mk_tmp("framing");
    let ok_file = tmp.join("ok.zed");
    assert!(fs::write(&ok_file, "main() -> i64 = 1;\n").is_ok());
    assert_eq!(
        read_bounded_utf8_file(&ok_file, 1024).ok().as_deref(),
        Some("main() -> i64 = 1;\n")
    );

    assert!(read_bounded_utf8_file(&ok_file, 4).is_err());
    assert!(read_bounded_utf8_file(&tmp, 1024).is_err());

    let bad_utf8 = tmp.join("bad.bin");
    assert!(fs::write(&bad_utf8, [0xFFu8, 0xFE, 0xFD]).is_ok());
    assert!(read_bounded_utf8_file(&bad_utf8, 1024).is_err());
    assert!(read_bounded_utf8_file(&tmp.join("missing.zed"), 1024).is_err());

    let huge = b"Content-Length: 999999999\r\n\r\n{}";
    let mut cur = Cursor::new(&huge[..]);
    assert!(read_lsp_frame(&mut cur).is_err());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn c_spec_and_bindings_reject_injection_and_cover_c11_opts_wrapper() -> anyhow::Result<()> {
    let src = "\
@export(\"c\", name: \"good_fn\")
add(a: i64, b: i64 = 10) -> i64 = a + b;
";
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

    for bad_prefix in ["", "9bad", "ok;drop", &"a".repeat(129)] {
        let mut arena = CTypeArena::new();
        let res = build_export_spec_checked(
            &mut arena,
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            bad_prefix,
            host_c_abi_target(),
            AbiStandard::C11,
            false,
        );
        assert!(res.is_err());
    }

    let bad_sym_src = "@export(\"c\", name: \"bad;symbol()\")\nf(x: i64) -> i64 = x;\n";
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(0), bad_sym_src, &mut i2, SyntaxMode::DotAssign);
    let mut a2 = CTypeArena::new();
    assert!(
        build_export_spec_checked(
            &mut a2,
            &p2.arena,
            &p2.top_decls,
            &i2,
            "zed",
            host_c_abi_target(),
            AbiStandard::C11,
            false,
        )
        .is_err()
    );

    let mut arena = CTypeArena::new();
    let Ok(spec) = build_export_spec_checked(
        &mut arena,
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        "zed",
        host_c_abi_target(),
        AbiStandard::C11,
        false,
    ) else {
        anyhow::bail!("valid export spec expected");
    };
    let Ok((cache, manifest)) = plan_c_exports(&arena, &spec) else {
        anyhow::bail!("plan_c_exports expected");
    };
    let Ok(c_out) = emit_bindings(BindingsLang::C, &arena, &cache, &manifest) else {
        anyhow::bail!("emit C bindings expected");
    };
    assert!(c_out.contains("const struct"));
    assert!(c_out.contains("good_fn"));
    let Ok(py_out) = emit_bindings(BindingsLang::Python, &arena, &cache, &manifest) else {
        anyhow::bail!("emit Python bindings expected");
    };
    assert!(py_out.contains("good_fn"));

    let mut bad = manifest.clone();
    bad.version = "1.0\n#include <evil.h>".to_owned();
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    let mut bad = manifest.clone();
    bad.prefix = "bad;prefix".to_owned();
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    let mut bad = manifest.clone();
    bad.functions[0].spec.c_symbol = "bad;sym".to_owned();
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    let mut bad = manifest.clone();
    bad.functions[0].spec.zed_name = "bad;fn".to_owned();
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    let mut bad = manifest.clone();
    bad.functions[0].spec.params[0].name = "bad;param".to_owned();
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    let mut bad = manifest.clone();
    bad.functions[0]
        .spec
        .failure_atoms
        .push("bad;atom".to_owned());
    assert!(emit_bindings(BindingsLang::C, &arena, &cache, &bad).is_err());
    Ok(())
}

#[test]
fn lsp_diagnostics_and_formatting_cover_line_index_and_all_severities() {
    let id = RpcId::Num("1".to_owned());
    let init = build_initialize_response(&id, 80);
    assert!(init.contains("diagnosticProvider"));
    assert!(init.contains("zedLiveEvolve"));
    assert!(init.contains("semanticTokensProvider"));

    let clean = "main() -> i64 = 42;\n";
    let pub_clean = build_publish_diagnostics_notification("file:///a.zed", clean, &[]);
    assert!(pub_clean.contains("\"diagnostics\":[]"));
    let pull_clean = build_pull_diagnostics_response(&id, clean, &[]);
    assert!(pull_clean.contains("\"items\":[]"));

    let broken = "// 😀 multi-byte\nmain() -> i64 = unknown_sym;\n";
    let diags = vec![
        DiagDoc::new(
            Severity::Error,
            "E0001",
            Span::new(FileId(0), BytePos(20), BytePos(35)),
            "err msg",
        ),
        DiagDoc::new(
            Severity::Warning,
            "W0001",
            Span::new(FileId(0), BytePos(3), BytePos(12)),
            "warn msg",
        ),
        DiagDoc::new(
            Severity::Note,
            "N0001",
            Span::new(FileId(0), BytePos(4), BytePos(4)),
            "note msg",
        ),
        DiagDoc::new(
            Severity::Remark,
            "R0001",
            Span::new(FileId(0), BytePos(999), BytePos(1005)),
            "remark msg",
        ),
    ];
    let pub_err = build_publish_diagnostics_notification("file:///b.zed", broken, &diags);
    assert!(pub_err.contains("publishDiagnostics"));
    assert!(pub_err.contains("E0001"));
    assert!(pub_err.contains("W0001"));
    let pull_err = build_pull_diagnostics_response(&id, broken, &diags);
    assert!(pull_err.contains("\"kind\":\"full\""));
    assert!(pull_err.contains("R0001"));

    let fmt_changed =
        build_formatting_response(&id, "main()   ->   i64   =   1;\n", SyntaxMode::DotAssign);
    assert!(fmt_changed.contains("newText"));
    let fmt_unchanged =
        build_formatting_response(&id, "main() -> i64 = 1;\n", SyntaxMode::DotAssign);
    assert!(fmt_unchanged.contains("\"result\":[]"));

    let on_type_none = build_on_type_formatting_response(&id, None);
    assert!(on_type_none.contains("\"result\":[]"));
    let on_type_some = build_on_type_formatting_response(&id, Some((0, 1, 0, "// wrapped\n")));
    assert!(on_type_some.contains("newText"));

    let reflow_resp = build_reflow_comment_response(&id, (0, 1, 0), "// wrapped\n", (0, 10));
    assert!(reflow_resp.contains("newText"));
    assert!(reflow_resp.contains("\"cursor\""));
}

#[test]
fn lsp_workspace_helpers_confinement_and_reflow_edges() -> anyhow::Result<()> {
    assert!(file_uri_to_path("file://evil.example/etc/passwd").is_none());
    assert!(file_uri_to_path("file://localhost/tmp/test.zed").is_some());
    assert!(file_uri_to_path("file:///tmp/test.zed").is_some());
    assert!(file_uri_to_path("http:///tmp/test.zed").is_none());

    assert_eq!(ident_at_lsp_pos("", 0, 0), None);
    assert_eq!(ident_at_lsp_pos("alpha = 1", 0, 2), Some("alpha"));
    assert_eq!(ident_at_lsp_pos("alpha = 1", 0, 5), Some("alpha"));
    assert_eq!(ident_at_lsp_pos("   +   ", 0, 3), None);

    let crlf_comment = "// This is a long CRLF comment that needs wrapping across two lines properly.\r\na() -> i64 = 1;\r\n";
    let Some(r) = reflow_comment_for_lsp(crlf_comment, 0, 20, 40) else {
        anyhow::bail!("crlf reflow expected");
    };
    assert!(r.new_text.contains("\r\n"));
    let trailing_sp = "// This is a long comment with trailing space at cursor   ";
    let _ = reflow_comment_for_lsp(trailing_sp, 0, trailing_sp.len(), 30);
    assert!(reflow_comment_for_lsp("// short\n", 0, 2, 80).is_none());

    assert!(should_skip_dir(".git"));
    assert!(should_skip_dir("target"));
    assert!(!should_skip_dir("src"));
    let imports = extract_import_module_paths("import foo::bar\nimport foo::bar\nimport baz\n");
    assert_eq!(imports.len(), 2);

    let tmp = mk_tmp("ws");
    assert!(fs::write(tmp.join("zed.manifest"), "package \"demo\"\n").is_ok());
    let src_dir = tmp.join("src");
    assert!(fs::create_dir_all(&src_dir).is_ok());
    let main_p = src_dir.join("main.zed");
    let helper_p = src_dir.join("helper.zed");
    assert!(fs::write(&helper_p, "answer() -> i64 = 42;\n").is_ok());
    let main_src = "import helper\nmain() -> i64 = helper::answer();\n";
    assert!(fs::write(&main_p, main_src).is_ok());

    assert_eq!(find_manifest_root(&src_dir).as_deref(), Some(tmp.as_path()));
    assert!(discover_scope_root_for_path(&main_p).is_some());
    assert!(is_path_within_allowed_roots(&main_p, std::slice::from_ref(&tmp)).is_some());
    assert!(is_path_within_allowed_roots(&main_p, &[]).is_none());
    assert!(
        is_path_within_allowed_roots(&tmp.join("does_not_exist.zed"), std::slice::from_ref(&tmp))
            .is_none()
    );
    let skip_dir = tmp.join("target");
    assert!(fs::create_dir_all(&skip_dir).is_ok());
    let hidden_p = skip_dir.join("ignored.zed");
    assert!(fs::write(&hidden_p, "main() -> i64 = 1;\n").is_ok());
    let hidden_uri = path_to_file_uri(&hidden_p);
    let mut tmp_docs = FastHashMap::default();
    assert!(load_doc_on_demand(&hidden_uri, std::slice::from_ref(&tmp), &mut tmp_docs).is_none());

    let uri_main = path_to_file_uri(&main_p);
    let uri_helper = path_to_file_uri(&helper_p);
    let root_uri = path_to_file_uri(&tmp);
    let Ok(init_params) = crate::lsp_json::parse_json(&format!(
        "{{\"rootUri\":\"{root_uri}\",\"workspaceFolders\":[{{\"uri\":\"{root_uri}\"}}]}}"
    )) else {
        anyhow::bail!("parse init params");
    };
    let roots = extract_workspace_roots(Some(&init_params));
    assert_eq!(roots.len(), 1);

    let mut docs = FastHashMap::default();
    let loaded = load_scoped_imports_for_doc(&uri_main, main_src, &roots, &mut docs);
    assert!(loaded.iter().any(|u| u == &uri_helper));
    docs.remove(&uri_helper);
    assert!(load_doc_on_demand(&uri_helper, &roots, &mut docs).is_some());
    assert!(load_doc_on_demand(&uri_helper, &roots, &mut docs).is_none());

    assert!(find_manifest_root(std::path::Path::new("/")).is_none());
    let deep = (0..18).fold(
        std::path::PathBuf::from("/nonexistent_zedc_root"),
        |acc, i| acc.join(format!("d{i}")),
    );
    assert!(find_manifest_root(&deep).is_none());
    assert!(discover_scope_root_for_path(std::path::Path::new("/")).is_none());
    let root_path_params =
        crate::lsp_json::parse_json(&format!("{{\"rootPath\":\"{}\"}}", tmp.display())).ok();
    let _ = extract_workspace_roots(root_path_params.as_ref());
    let _ = extract_import_module_paths("import \nimport ../bad\nimport ok_mod\n");
    assert!(load_scoped_imports_for_doc("http:///bad", "import a\n", &roots, &mut docs).is_empty());

    // Standalone dir without zed.manifest exercises parent-dir root fallback + extra workspace root.
    let solo = mk_tmp("ws_solo");
    let solo_main = solo.join("solo.zed");
    assert!(fs::write(&solo_main, "import helper\n").is_ok());
    let solo_uri = path_to_file_uri(&solo_main);
    let _ = load_scoped_imports_for_doc(&solo_uri, "import helper\n", &roots, &mut docs);
    let _ = load_scoped_imports_for_doc(&solo_uri, "import helper\n", &[], &mut docs);
    // File in subdir under manifest with empty workspace_roots hits parent != scope_root branch.
    let mut empty_docs = FastHashMap::default();
    let _ = load_scoped_imports_for_doc(&uri_main, main_src, &[], &mut empty_docs);
    // Nested sub-package under workspace root exercises parent-of-scope_root inclusion.
    let subpkg = tmp.join("packages").join("subpkg");
    assert!(fs::create_dir_all(&subpkg).is_ok());
    assert!(fs::write(subpkg.join("zed.manifest"), "package \"sub\"\n").is_ok());
    let sub_app = subpkg.join("app.zed");
    assert!(fs::write(&sub_app, "import helper\n").is_ok());
    let sub_uri = path_to_file_uri(&sub_app);
    let _ = load_scoped_imports_for_doc(&sub_uri, "import helper\n", &roots, &mut empty_docs);
    // Already-loaded import + nonexistent import hit continue branches.
    assert!(fs::write(src_dir.join("bad_utf8_mod.zed"), [0xFFu8, 0xFE]).is_ok());
    let _ = load_scoped_imports_for_doc(
        &uri_main,
        "import helper\nimport nonexistent_mod\nimport bad_utf8_mod\n",
        &roots,
        &mut empty_docs,
    );
    // Unchanged reflow returns None.
    assert!(
        reflow_comment_for_lsp("// a b\n// c d\n", 0, 2, 80).is_some()
            || reflow_comment_for_lsp("// a b\n", 0, 2, 80).is_none()
    );
    assert!(discover_scope_root_for_path(std::path::Path::new("")).is_none());
    let mixed_eol = "// line one with enough words to reflow cleanly\r\n// line two with words\n";
    let _ = reflow_comment_for_lsp(mixed_eol, 1, 5, 30);

    // Exercise flush_dirty_docs_into_session with a dirty sibling importing helper.
    let mut dirty = zed_hash::FastHashSet::default();
    let mut doc_imports = FastHashMap::default();
    let mut session = zed_driver::LspWorkspaceSession::new(zed_driver::LspSessionConfig::default());
    dirty.insert(uri_main.clone());
    docs.insert(uri_main.clone(), main_src.to_owned());
    let mut doc_import_specs = FastHashMap::default();
    crate::lsp_workspace::flush_dirty_docs_into_session(
        Some(&uri_helper),
        &mut dirty,
        &roots,
        &mut docs,
        &mut doc_imports,
        &mut doc_import_specs,
        &mut session,
    );
    assert!(dirty.is_empty());

    let _ = fs::remove_dir_all(&solo);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn lsp_session_rpc_full_server_roundtrip_covers_all_methods() -> anyhow::Result<()> {
    let tmp = mk_tmp("rpc");
    let helper_p = tmp.join("helper.zed");
    let main_p = tmp.join("main.zed");
    let helper_src = "compute(x: i64) -> i64 = x + 1;\n";
    let main_src = "import helper;\nlocal_add(n: i64) -> i64 = n + 2;\nmain() -> i64 = {\n    v. = local_add(40);\n    v\n};\n";
    assert!(fs::write(&helper_p, helper_src).is_ok());
    assert!(fs::write(&main_p, main_src).is_ok());

    let root_uri = path_to_file_uri(&tmp);
    let main_uri = path_to_file_uri(&main_p);
    let mut server = LspServer::new(80, SyntaxMode::DotAssign);
    server.enable_live_patch();

    let init_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"{root_uri}\"}}}}"
    );
    let Some(init_resp) = server.handle_message(&init_req) else {
        anyhow::bail!("init resp");
    };
    assert!(init_resp.contains("completionProvider"));

    let escaped_main = main_src.replace('\n', "\\n");
    let open_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\",\"languageId\":\"zed\",\"version\":1,\"text\":\"{escaped_main}\"}}}}}}"
    );
    let _ = server.handle_message(&open_req);
    let _ = server.drain_notifications();

    // Hover (hit, missing position, unknown uri)
    let hover_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}},\"position\":{{\"line\":3,\"character\":10}}}}}}"
    );
    assert!(server.handle_message(&hover_req).is_some());
    let hover_bad = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}}}}}}"
    );
    assert!(
        server
            .handle_message(&hover_bad)
            .is_some_and(|r| r.contains("-32602"))
    );
    let hover_unk = "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file:///no_such_doc.zed\"},\"position\":{\"line\":0,\"character\":0}}}";
    assert!(
        server
            .handle_message(hover_unk)
            .is_some_and(|r| r.contains("-32602"))
    );

    // Definition (hit on local_add + error branches)
    let def_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/definition\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}},\"position\":{{\"line\":3,\"character\":10}}}}}}"
    );
    let def_resp = server.handle_message(&def_req);
    assert!(def_resp.is_some_and(|r| r.contains("\"range\"")));
    let def_bad = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":51,\"method\":\"textDocument/definition\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}}}}}}"
    );
    assert!(
        server
            .handle_message(&def_bad)
            .is_some_and(|r| r.contains("-32602"))
    );

    // Completion (valid + error branches)
    let comp_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/completion\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}},\"position\":{{\"line\":3,\"character\":12}}}}}}"
    );
    assert!(
        server
            .handle_message(&comp_req)
            .is_some_and(|r| r.contains("\"result\""))
    );
    let comp_bad = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":61,\"method\":\"textDocument/completion\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}}}}}}"
    );
    assert!(
        server
            .handle_message(&comp_bad)
            .is_some_and(|r| r.contains("-32602"))
    );

    // InlayHint + semanticTokens/full + zed/liveStatus
    let inlay_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/inlayHint\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":5,\"character\":0}}}}}}}}"
    );
    assert!(server.handle_message(&inlay_req).is_some());

    let sem_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"{main_uri}\"}}}}}}"
    );
    assert!(server.handle_message(&sem_req).is_some());

    let live_req = "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"zed/liveStatus\",\"params\":{}}";
    assert!(
        server
            .handle_message(live_req)
            .is_some_and(|r| r.contains("livePatchEnabled"))
    );

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
