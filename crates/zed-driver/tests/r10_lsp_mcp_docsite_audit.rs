//! Deep multi-unit LSP, MCP/Agent query & Doc-Site soundness audit suite (`R10`).
//!
//! Verifies:
//! 1. Multi-unit `zed/backend/arm64_full/mop_rules.zed` hover on `ArmInst`
//!    (resolving to its real type, never `never`) and `F12` go-to-definition to
//!    `encode.zed`, plus `refresh_unit_overlay`;
//! 2. Multi-unit selective & aliased `import` resolution, `local` visibility
//!    isolation, BLAKE3 `SourceIdentical` / `InterfaceEarlyCutoff` /
//!    `DirtyConePropagated` invalidation, and fail-closed session error paths;
//! 3. UTF-8 / multi-byte emoji / surrogate-pair & out-of-bounds LSP positions
//!    across `hover`, `goto_definition`, `complete`, `semantic_tokens`, and
//!    `line_col_to_byte_offset`;
//! 4. Agent/MCP `query_source` backend contract on valid & malformed inputs;
//! 5. `doc_site` XSS escaping (`<script>`, `javascript:`, `vbscript:`, `data:`,
//!    protocol-relative `//`, attribute injection), `{@eval}` unfolding,
//!    malformed doc comments / non-ASCII UTF-8, and symlink refusal.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::lsp_session::features::line_col_to_byte_offset;
use zed_driver::{
    DocSiteConfig, DocWorkspace, EditCutoffKind, LspSessionConfig, LspSessionError,
    LspWorkspaceSession, QueryMode, SyntaxMode, build_doc_site_from_workspace,
    extract_doc_module_source, highlight_zed_code, parse_commonmark, parse_inlines, parse_zed_doc,
    query_source, render_query,
};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_lsp_docsite_audit_{tag}_{}_{n}",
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

fn find_ident_pos(source: &str, needle_line_sub: &str, ident: &str) -> Option<(usize, usize)> {
    for (line_idx, line) in source.lines().enumerate() {
        if line.contains(needle_line_sub)
            && let Some(byte_col) = line.find(ident)
        {
            let scalar_col = line[..byte_col].chars().count();
            return Some((line_idx, scalar_col));
        }
    }
    None
}

#[test]
fn multi_unit_mop_rules_arminst_hover_is_not_never_and_f12_jumps_to_encode() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mop_path = fs::canonicalize(root.join("zed/backend/arm64_full/mop_rules.zed"))?;
    let enc_path = fs::canonicalize(root.join("zed/backend/arm64_full/encode.zed"))?;
    let mop_src = fs::read_to_string(&mop_path)?;
    let enc_src = fs::read_to_string(&enc_path)?;
    let mop_uri = format!("file://{}", mop_path.display());
    let enc_uri = format!("file://{}", enc_path.display());

    let mut session = LspWorkspaceSession::new(LspSessionConfig::default());
    session.open_unit(&enc_uri, &enc_src, &[])?;
    session.open_unit(&mop_uri, &mop_src, &[&enc_uri])?;
    assert!(session.refresh_unit_overlay(&mop_uri));

    let (line, col) = find_ident_pos(&mop_src, "ArmInst", "ArmInst")
        .ok_or("ArmInst reference not found in mop_rules.zed")?;
    let hover = session
        .hover(&mop_uri, line, col)
        .ok_or("expected hover for ArmInst in mop_rules.zed")?;
    assert_eq!(hover.name, "ArmInst");
    let ty = hover
        .inferred_type
        .as_deref()
        .ok_or("expected inferred_type for ArmInst")?;
    assert_ne!(ty, "never", "ArmInst hover must not degrade to `never`");
    assert!(!ty.is_empty(), "ArmInst inferred_type must be non-empty");

    let loc = session
        .goto_definition(&mop_uri, line, col)
        .ok_or("expected F12 goto_definition for ArmInst")?;
    assert!(
        loc.uri.ends_with("encode.zed"),
        "expected F12 to jump to encode.zed, got {}",
        loc.uri
    );
    Ok(())
}

#[test]
fn multi_unit_imports_dirty_cone_and_error_paths_are_sound() -> TestRes {
    let base_uri = "file:///audit_ws/math_base.zed";
    let mid_uri = "file:///audit_ws/mid_mod.zed";
    let leaf_uri = "file:///audit_ws/leaf_mod.zed";
    let other_uri = "file:///audit_ws/unrelated.zed";

    let base_v1 = "local secret() -> int = 99;\nadd_one(x: int) -> int = x + 1;\n";
    let base_v2_body = "local secret() -> int = 99;\nadd_one(x: int) -> int = x + 2;\n";
    let base_v3_sig = "local secret() -> int = 99;\nadd_one(x: int, y: int) -> int = x + y;\n";
    let mid_src = "import math_base.{ add_one };\nuse_add(v: int) -> int = add_one(v);\n";
    let leaf_src = "import math_base as mb;\nwrap(v: int) -> int = mb.add_one(v);\n";
    let other_src = "standalone() -> int = 7;\n";

    let mut session = LspWorkspaceSession::new(LspSessionConfig::default());
    let r0 = session.open_unit(base_uri, base_v1, &[])?;
    assert_eq!(r0.cutoff, EditCutoffKind::InitialOpen);
    assert_eq!(r0.units_recompiled, 1);
    session.open_unit(mid_uri, mid_src, &[base_uri])?;
    session.open_unit(leaf_uri, leaf_src, &[base_uri])?;
    session.open_unit(other_uri, other_src, &[])?;
    assert_eq!(session.open_unit_count(), 4);
    assert_eq!(session.unit_source(other_uri), Some(other_src));

    // Selective import hover & F12 across sibling units.
    let (mline, mcol) = find_ident_pos(mid_src, "add_one(v)", "add_one").ok_or("add_one in mid")?;
    let mhover = session
        .hover(mid_uri, mline, mcol)
        .ok_or("expected cross-file hover for selective import")?;
    assert_eq!(mhover.name, "add_one");
    let mdef = session
        .goto_definition(mid_uri, mline, mcol)
        .ok_or("expected cross-file F12 for selective import")?;
    assert_eq!(mdef.uri, base_uri);

    // Unit-alias qualified hover & F12 (`mb.add_one`).
    let (lline, lcol) =
        find_ident_pos(leaf_src, "mb.add_one", "add_one").ok_or("mb.add_one in leaf")?;
    let ldef = session
        .goto_definition(leaf_uri, lline, lcol)
        .ok_or("expected cross-file F12 for unit alias")?;
    assert_eq!(ldef.uri, base_uri);

    // SourceIdentical early cutoff.
    let same = session.apply_unit_edit(base_uri, base_v1)?;
    assert_eq!(same.cutoff, EditCutoffKind::SourceIdentical);
    assert_eq!(same.units_recompiled, 0);
    assert_eq!(same.lld_invocations, 0);

    // Body-only edit -> InterfaceEarlyCutoff (zero downstream recompilation).
    let body_edit = session.apply_unit_edit(base_uri, base_v2_body)?;
    assert_eq!(body_edit.cutoff, EditCutoffKind::InterfaceEarlyCutoff);
    assert_eq!(body_edit.units_recompiled, 1);
    assert!(body_edit.downstream_recompiled.is_empty());

    // Signature edit -> DirtyConePropagated to mid + leaf, unrelated untouched.
    let sig_edit = session.apply_unit_edit(base_uri, base_v3_sig)?;
    assert_eq!(sig_edit.cutoff, EditCutoffKind::DirtyConePropagated);
    assert!(sig_edit.downstream_recompiled.contains(&mid_uri.to_owned()));
    assert!(
        sig_edit
            .downstream_recompiled
            .contains(&leaf_uri.to_owned())
    );
    assert!(
        !sig_edit
            .downstream_recompiled
            .contains(&other_uri.to_owned())
    );
    assert_eq!(sig_edit.lld_invocations, 0);

    // Fail-closed error paths & close_unit edge detachment.
    assert!(matches!(
        session.fast_dev_link_unit("file:///missing.zed"),
        Err(LspSessionError::UnknownUri { .. })
    ));
    assert!(matches!(
        session.live_patch_function(base_uri, "add_one"),
        Err(LspSessionError::CapabilityDenied { .. })
    ));
    assert!(matches!(
        session.invoke_live_function("no_such_fn", &[]),
        Err(LspSessionError::UnknownLiveFunction { .. })
    ));
    assert!(session.unit_diagnostics(other_uri).is_some());
    assert!(session.unit_diagnostics("file:///missing.zed").is_none());
    assert!(!session.refresh_unit_overlay("file:///missing.zed"));
    assert!(session.close_unit(leaf_uri));
    assert!(!session.close_unit(leaf_uri));
    assert_eq!(session.open_unit_count(), 3);
    assert_eq!(session.live_status().open_units, 3);
    Ok(())
}

#[test]
fn utf8_multibyte_emoji_and_oob_lsp_positions_never_panic() -> TestRes {
    let src = "// café λ 🚀 emoji prefix\n\
               greet() -> Utf8String = \"🚀 café λ\";\n\
               compute(x: int) -> int = x + 42;\n";
    let uri = "file:///audit_ws/utf8_probe.zed";
    let mut session = LspWorkspaceSession::new(LspSessionConfig::default());
    session.open_unit(uri, src, &[])?;

    // Verify UTF-16 semantic token lengths for surrogate-pair emoji string literal.
    let toks = session.semantic_tokens(uri);
    assert!(!toks.is_empty());
    let has_string_tok = toks.iter().any(|t| t.token_type == 6 && t.length >= 10);
    assert!(
        has_string_tok,
        "expected UTF-16 encoded string literal token length >= 10 for emoji string"
    );

    // Sweep valid, end-of-line, and wildly out-of-bounds positions.
    for line in [0usize, 1, 2, 3, 999] {
        for col in [0usize, 1, 5, 12, 40, 9999] {
            let off = line_col_to_byte_offset(src, line, col);
            assert!(
                src.is_char_boundary(off as usize),
                "line_col_to_byte_offset({line}, {col}) returned non-char-boundary {off}"
            );
            let _ = session.hover(uri, line, col);
            let _ = session.goto_definition(uri, line, col);
            let _ = session.complete(uri, line, col);
        }
    }

    // Hover & goto_definition on `compute` on line 2 after multi-byte lines above.
    let (cline, ccol) = find_ident_pos(src, "compute(x:", "compute").ok_or("compute pos")?;
    let hover = session
        .hover(uri, cline, ccol)
        .ok_or("expected hover for compute")?;
    assert_eq!(hover.name, "compute");
    Ok(())
}

#[test]
fn agent_mcp_query_backend_handles_valid_and_malformed_queries_safely() -> TestRes {
    let src = "/// Adds two integers.\nadd(a: int, b: int) -> int = a + b;\n\
               sub(a: int, b: int) -> int = a - b;\n";
    let hits = query_source("audit.zed", src, &QueryMode::Refs("add".to_owned()))?;
    assert_eq!(hits.hits.len(), 1);
    assert_eq!(hits.hits[0].name, "add");
    let json = render_query(&hits, true);
    assert!(json.contains("\"add\""));
    assert!(json.starts_with('{') && json.ends_with('}'));

    // Empty / non-matching filter must return empty hits without panicking.
    let none = query_source(
        "audit.zed",
        src,
        &QueryMode::Refs("nonexistent_sym_xyz".to_owned()),
    )?;
    assert!(none.hits.is_empty());

    // Malformed syntax input must not panic.
    let malformed = "fn ((( broken @@@ 🚀\n";
    let _ = query_source(
        "broken.zed",
        malformed,
        &QueryMode::Refs("broken".to_owned()),
    );
    Ok(())
}

#[test]
fn doc_site_blocks_xss_escapes_html_unfolds_eval_and_survives_malformed_docs() -> TestRes {
    let src = r#"//! Module with XSS probes: <script>alert(1)</script>
//! Evil links: [js](javascript:alert(1)), [mixed](JaVaScRiPt:alert(2)),
//! [data](data:text/html,<script>alert(3)</script>), [vb](vbscript:msgbox(1)),
//! [proto](//evil.example/x), [attr](https://example.com/" onclick="alert(1)).
//! Unclosed directive {@link missing and deep nesting [[[[[[****>>>> 🚀 café.
//! Value unfolding preview: {@eval 20 + 22}.

/// Computes `<script>x</script>` with **bold** and `1 < 2 && 3 > 2`.
///
/// ## Params
/// - [x]: Value with <img src=x onerror=alert(1)> and café 🚀.
///
/// ## Examples
/// ```zed
/// add_safe(20)
/// ```
///
/// ```
/// // unclosed fence test below
add_safe(x: int) -> int = x + 22;
"#;
    let cfg = DocSiteConfig {
        strict_links: false,
        ..DocSiteConfig::default()
    };
    let m = extract_doc_module_source("pkg_xss", "mod_xss", "mod_xss.zed", src, cfg)?;
    let ws = DocWorkspace::from_modules(vec![m]);
    let tmp = TempDirGuard::new("xss")?;

    let rep = build_doc_site_from_workspace(&ws, tmp.path(), cfg)?;
    assert_eq!(rep.modules, 1);

    let mod_html = fs::read_to_string(tmp.path().join("modules/pkg_xss/mod_xss.html"))?;
    let idx_html = fs::read_to_string(tmp.path().join("index.html"))?;
    let search_json = fs::read_to_string(tmp.path().join("assets/search_index.json"))?;

    // Zero raw XSS payloads anywhere in rendered HTML.
    for html in [&mod_html, &idx_html] {
        assert!(!html.contains("<script>alert"), "raw <script> leaked!");
        assert!(!html.contains("<img src=x"), "raw <img> tag leaked!");
        assert!(
            !html.contains("javascript:alert"),
            "javascript: href leaked!"
        );
        assert!(
            !html.contains("JaVaScRiPt:"),
            "mixed-case javascript: leaked!"
        );
        assert!(!html.contains("vbscript:"), "vbscript: href leaked!");
        assert!(!html.contains("data:text/html"), "data: href leaked!");
        assert!(
            !html.contains("href=\"//evil.example"),
            "protocol-relative // leaked!"
        );
        assert!(
            !html.contains("\" onclick=\""),
            "unescaped attribute injection leaked!"
        );
    }
    // Escaped text & {@eval 20 + 22} unfolding must be present.
    assert!(mod_html.contains("&lt;script&gt;alert(1)&lt;/script&gt;"));
    assert!(
        mod_html.contains("42"),
        "expected {{@eval 20 + 22}} to unfold to 42"
    );
    assert!(search_json.contains("add_safe"));

    // Direct stress on parsers/highlighter with adversarial malformed UTF-8/Markdown.
    let adv = "[[[[[[[[[[[(((((((((```````$$$$$${@unclosed\n🚀é\n> > > > > **unclosed";
    let _ = parse_commonmark(adv);
    let _ = parse_inlines(adv);
    let _ = parse_zed_doc(&[adv.to_owned()]);
    let hl = highlight_zed_code(
        "x = \"<script>🚀</script>\" // <b>cmt</b>\n",
        SyntaxMode::DotAssign,
    );
    assert!(!hl.contains("<script>"));
    assert!(!hl.contains("<b>cmt</b>"));
    Ok(())
}

#[cfg(unix)]
#[test]
fn doc_site_refuses_symlinked_output_root() -> TestRes {
    use std::os::unix::fs::symlink;

    let tmp = TempDirGuard::new("symlink")?;
    let real_dir = tmp.path().join("real");
    let link_dir = tmp.path().join("link");
    fs::create_dir_all(&real_dir)?;
    symlink(&real_dir, &link_dir)?;

    let m = extract_doc_module_source(
        "p",
        "m",
        "m.zed",
        "f() -> int = 1;\n",
        DocSiteConfig::default(),
    )?;
    let ws = DocWorkspace::from_modules(vec![m]);
    let res = build_doc_site_from_workspace(&ws, &link_dir, DocSiteConfig::default());
    assert!(res.is_err(), "doc_site must refuse symlinked output root");
    Ok(())
}

#[test]
fn lsp_session_and_cross_file_edge_paths_are_sound() -> TestRes {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });

    // 1. Unopened apply_unit_edit opens the unit; refresh_unit_overlay on non-file URI returns false.
    let base_uri = "mem://ws/edge_base.zed";
    let base_src =
        "local secret(x: int) -> int = x * 2;\npublic_fn(x: int) -> int = secret(x) + 1;\n";
    let opened = sess.apply_unit_edit(base_uri, base_src)?;
    assert_eq!(opened.cutoff, EditCutoffKind::InitialOpen);
    assert!(!sess.refresh_unit_overlay(base_uri));
    assert!(!sess.refresh_unit_overlay("mem://ws/does_not_exist.zed"));

    // 2. Unaliased `import edge_base;` + explicit dep edge exercises:
    //    - `complete` upstream dep closure (`filter_map`/`filter`/`map`),
    //    - `ImportKind::Unit { alias: None }` default alias fallback,
    //    - `find_exported_def` hiding `local secret`,
    //    - `should_try_cross_file` on unknown/never spans,
    //    - `close_unit(base_uri)` detaching reverse-dep `deps.remove(&idx)`.
    let user_uri = "mem://ws/edge_user.zed";
    let user_src = concat!(
        "import edge_base;\n",
        "use_pub(x: int) -> int = edge_base.public_fn(x);\n",
        "use_loc(x: int) -> int = edge_base.secret(x);\n",
    );
    sess.open_unit(user_uri, user_src, &[base_uri])?;
    let items = sess.complete(user_uri, 1, 25);
    assert!(!items.is_empty(), "expected completions with upstream dep");
    let pub_col = user_src
        .lines()
        .nth(1)
        .and_then(|l| l.find("public_fn"))
        .ok_or("missing public_fn")?;
    let loc_col = user_src
        .lines()
        .nth(2)
        .and_then(|l| l.find("secret"))
        .ok_or("missing secret")?;
    let pub_def = sess.goto_definition(user_uri, 1, pub_col);
    assert_eq!(pub_def.as_ref().map(|d| d.uri.as_str()), Some(base_uri));
    assert!(
        sess.goto_definition(user_uri, 2, loc_col)
            .is_none_or(|d| d.uri != base_uri),
        "local symbol must not resolve cross-file"
    );

    // 3. Empty unit exercises `ident_at_offset` empty-source path; broken unit exercises
    //    `fast_dev_link_unit` when `unit_image` is `None`.
    let empty_uri = "mem://ws/empty.zed";
    sess.open_unit(empty_uri, "", &[])?;
    assert!(sess.hover(empty_uri, 0, 0).is_none());

    let broken_uri = "mem://ws/broken.zed";
    sess.open_unit(broken_uri, "bad(x: int) -> int = @@@;\n", &[])?;
    assert!(matches!(
        sess.fast_dev_link_unit(broken_uri),
        Err(LspSessionError::UnitImage(_))
    ));

    // 4. Extern C declaration exercises `foreign_sig` closure in `cross_file.rs`.
    let ffi_uri = "mem://ws/ffi_edge.zed";
    let ffi_src = "extern \"C\" c_abs(x: i32) -> i32;\ncall_c(n: i32) -> i32 = c_abs(n);\n";
    sess.open_unit(ffi_uri, ffi_src, &[])?;
    let _ = sess.hover(ffi_uri, 1, 24);

    // 5. Closing `base_uri` while `user_uri` depends on it detaches reverse edges cleanly.
    assert!(sess.close_unit(base_uri));
    assert!(!sess.close_unit(base_uri));
    Ok(())
}
