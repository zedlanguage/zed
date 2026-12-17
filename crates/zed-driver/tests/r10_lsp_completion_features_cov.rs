//! Coverage closure & soundness audit suite for `lsp_session/{completion,completion_dot,
//! member_spans,features,unit_image}.rs` and `doc_site/{mod,trust_box,verify}.rs` (`R10`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::lsp_session::completion::CompletionItemKind;
use zed_driver::lsp_session::features::{
    InlayFactKind, build_span_index, line_col_to_byte_offset, lookup_span_at,
};
use zed_driver::lsp_session::unit_image::{
    PatchableUnitImage, PrelinkedHostImage, RelocKind, RelocTarget, UnitImageError, UnitReloc,
};
use zed_driver::{
    CompileConfig, DocIssue, DocIssueKind, DocSiteConfig, DocTrustBoundary, DocWorkspace,
    LspSessionConfig, LspWorkspaceSession, SyntaxMode, build_doc_site, collect_runnable_zed_fences,
    compile_source_with_mode, extract_doc_module_source, extract_doc_workspace, format_doc_issue,
    render_module_markdown, render_trust_boundary_html, render_trust_boundary_markdown,
    verify_doc_workspace,
};
use zed_hash::{Domain, Hasher};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_lsp_cov_{tag}_{}_{n}", std::process::id()));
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

fn find_line_col(src: &str, needle: &str) -> Result<(usize, usize), Box<dyn Error>> {
    for (li, line) in src.lines().enumerate() {
        if let Some(byte_col) = line.find(needle) {
            let char_col = line[..byte_col].chars().count();
            return Ok((li, char_col));
        }
    }
    Err(format!("needle `{needle}` not found").into())
}

#[test]
fn dot_completion_fields_ufcs_this_union_and_upstream_imports() -> TestRes {
    for kind in [
        CompletionItemKind::Field,
        CompletionItemKind::Method,
        CompletionItemKind::Function,
        CompletionItemKind::Variable,
        CompletionItemKind::Parameter,
        CompletionItemKind::Struct,
        CompletionItemKind::TypeAlias,
        CompletionItemKind::Unit,
    ] {
        assert!(kind.lsp_code() > 0);
        assert!(!kind.as_str().is_empty());
    }

    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });

    let up_uri = "mem://ws/math_lib.zed";
    let up_src = concat!(
        "struct Vec2 { x: int, y: int }\n",
        "type Coord = int;\n",
        "local hidden_fn(n: int) -> int = n;\n",
        "pub_add(a: int, b: int) -> int = a + b;\n",
        "pub_val = 7;\n",
        "Vec2.norm() -> int = this.x + this.y;\n",
    );
    sess.open_unit(up_uri, up_src, &[])?;

    let other_uri = "mem://ws/other_mod.zed";
    sess.open_unit(other_uri, "other_fn() -> int = 1;\n", &[])?;

    let user_uri = "mem://ws/user_comp.zed";
    let user_src = concat!(
        "import math_lib as ml;\n",
        "import math_lib.{ pub_add, Vec2, Coord, pub_val };\n",
        "struct Pt { px: int, py: Utf8String }\n",
        "Pt.sum_x() -> int = this.px;\n",
        "Pt.add_k(k: int) -> int = this.px + k;\n",
        "pt_helper(p: Pt) -> int = p.px;\n",
        "pt_scale(p: Pt, k: int) -> int = p.px * k;\n",
        "zero_int() -> int = 42;\n",
        "hole_fn(p: Pt) -> int { _ = p; ? }\n",
        "use_all(p: Pt, u: Pt | #missing) -> int {\n",
        "  a = p.px;\n",
        "  b = u.px;\n",
        "  c = ml.pub_add(1, 2);\n",
        "  e = 0..10;\n",
        "  _ = e;\n",
        "  a + b + c\n",
        "}\n",
    );
    sess.open_unit(user_uri, user_src, &[up_uri, other_uri])?;

    let (p_line, p_col) = find_line_col(user_src, "p.px")?;
    let p_items = sess.complete(user_uri, p_line, p_col + 2);
    assert!(
        p_items
            .iter()
            .any(|i| i.label == "px" && i.kind == CompletionItemKind::Field)
    );
    assert!(
        p_items
            .iter()
            .any(|i| i.label == "sum_x" && i.insert_text == "sum_x()")
    );
    assert!(
        p_items
            .iter()
            .any(|i| i.label == "add_k" && i.insert_text == "add_k")
    );
    assert!(p_items.iter().any(|i| i.label == "pt_helper"));

    let (u_line, u_col) = find_line_col(user_src, "u.px")?;
    let u_items = sess.complete(user_uri, u_line, u_col + 2);
    assert!(u_items.iter().any(|i| i.label == "px"));

    let (t_line, t_col) = find_line_col(user_src, "this.px")?;
    let t_items = sess.complete(user_uri, t_line, t_col + 5);
    assert!(t_items.iter().any(|i| i.label == "px"));

    let (m_line, m_col) = find_line_col(user_src, "ml.pub_add")?;
    let m_items = sess.complete(user_uri, m_line, m_col + 3);
    assert!(m_items.iter().any(|i| i.label == "pub_add"));
    assert!(!m_items.iter().any(|i| i.label == "hidden_fn"));

    let (h_line, h_col) = find_line_col(user_src, "? }")?;
    let h_items = sess.complete(user_uri, h_line, h_col);
    assert!(
        h_items
            .iter()
            .any(|i| i.label == "zero_int" || i.label == "pub_add")
    );

    let (ty_line, ty_col) = find_line_col(user_src, "p: Pt")?;
    let ty_items = sess.complete(user_uri, ty_line, ty_col + 3);
    assert!(
        ty_items
            .iter()
            .any(|i| i.label == "Pt" || i.label == "Vec2")
    );

    let (r_line, r_col) = find_line_col(user_src, "0..10")?;
    let _ = sess.complete(user_uri, r_line, r_col + 3);

    assert!(sess.complete("mem://ws/unknown.zed", 0, 0).is_empty());

    let edge_uri = "mem://ws/dot_edge.zed";
    let edge_src = "f() -> int = 1;\n// .x zz.\n";
    sess.open_unit(edge_uri, edge_src, &[up_uri])?;
    assert!(sess.complete(edge_uri, 1, 4).is_empty());
    assert!(sess.complete(edge_uri, 1, 9).is_empty());
    Ok(())
}

#[test]
fn member_spans_features_inlays_and_hover_cover_all_variants() -> TestRes {
    for k in [
        InlayFactKind::Type,
        InlayFactKind::FailProp,
        InlayFactKind::LiveSlot,
        InlayFactKind::WatchProbe,
    ] {
        assert!(!k.as_str().is_empty());
    }

    let crlf = "a🚀\r\nbé\r\n";
    assert_eq!(line_col_to_byte_offset(crlf, 0, 1), 1);
    assert_eq!(line_col_to_byte_offset(crlf, 1, 0), 7);
    assert_eq!(line_col_to_byte_offset(crlf, 1, 99), 10);
    assert_eq!(line_col_to_byte_offset(crlf, 99, 0), crlf.len() as u32);

    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });
    let uri = "mem://ws/members_feat.zed";
    let src = concat!(
        "/// Point struct doc.\n",
        "struct Pt { x: int, y: int }\n",
        "Pt.mag(this) -> int = this.x + this.y;\n",
        "ufcs_dbl(p: Pt) -> int = p.x * 2;\n",
        "type AliasInt = int;\n",
        "fallible(a: int, b: int) -> int | #divByZero = a / b;\n",
        "use_members(p: Pt) -> int = {\n",
        "  rec = { k: 10, v: 20 };\n",
        "  s = p.x + rec.k + p.mag() + p.ufcs_dbl();\n",
        "  s\n",
        "};\n",
        "//> 2 + 3\n",
        "//> bad_ident_xyz\n",
    );
    sess.open_unit(uri, src, &[])?;

    for needle in ["p.x", "rec.k", "p.mag", "p.ufcs_dbl"] {
        let (li, ci) = find_line_col(src, needle)?;
        let dot_off = needle.find('.').ok_or("dot")? + 1;
        let hv = sess.hover(uri, li, ci + dot_off);
        assert!(hv.is_some(), "expected hover for `{needle}`");
        let def = sess.goto_definition(uri, li, ci + dot_off);
        assert!(def.is_some(), "expected goto_definition for `{needle}`");
    }

    let (fl, fc) = find_line_col(src, "fallible(")?;
    let fhv = sess.hover(uri, fl, fc).ok_or("fallible hover")?;
    assert!(fhv.markdown.contains("#divByZero"));
    let (pl, pc) = find_line_col(src, "struct Pt")?;
    let phv = sess.hover(uri, pl, pc + 7).ok_or("Pt hover")?;
    assert!(phv.markdown.contains("Point struct doc."));

    let inlays = sess.inlay_facts(uri);
    assert!(inlays.iter().any(|h| h.kind == InlayFactKind::Type));
    assert!(inlays.iter().any(|h| h.kind == InlayFactKind::FailProp));
    assert!(inlays.iter().any(|h| h.kind == InlayFactKind::WatchProbe));

    let unit = compile_source_with_mode(
        "members_feat.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let spans = build_span_index(&unit, src.len());
    assert!(!spans.is_empty());
    let first = &spans[0];
    assert!(lookup_span_at(&spans, first.start_byte).is_some());
    assert!(lookup_span_at(&[], 0).is_none());
    Ok(())
}

#[test]
fn unit_image_reloc_kinds_hot_patch_and_error_paths() -> TestRes {
    assert_eq!(RelocKind::X86Pc32.patch_width(), 4);
    assert_eq!(RelocKind::ArmCall26.patch_width(), 4);
    assert_eq!(RelocKind::PltStub.patch_width(), 4);
    assert_eq!(RelocKind::X86Abs64.patch_width(), 8);

    let src = "helper(x: int) -> int = x + 1;\nmain() -> int = helper(41);\n";
    let unit = compile_source_with_mode(
        "img_test.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let sf = unit.sources.get(unit.file_id);
    let mut img =
        PatchableUnitImage::from_zir("mem://img_test.zed", &elab.module, &unit.interner, sf);
    let host = PrelinkedHostImage::default();

    let h_idx = img.atom_index_by_name("helper").ok_or("missing helper")?;
    let m_idx = img.atom_index_by_name("main").ok_or("missing main")?;
    assert!(img.atom_addr(host, h_idx).is_some());
    assert!(img.atom_addr(host, 9999).is_none());

    let link_ok = img.fast_dev_link(host)?;
    assert_eq!(link_ok.lld_invocations, 0);
    assert_eq!(link_ok.compiler_syms, 0);

    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("patch_v2");
    let d2 = hasher.finish();

    let valid_relocs = vec![
        UnitReloc {
            offset: 8,
            kind: RelocKind::X86Pc32,
            target: RelocTarget::LocalAtom(h_idx),
            addend: 0,
        },
        UnitReloc {
            offset: 16,
            kind: RelocKind::X86Abs64,
            target: RelocTarget::HostRtSym(0),
            addend: 4,
        },
        UnitReloc {
            offset: 24,
            kind: RelocKind::ArmCall26,
            target: RelocTarget::LocalAtom(h_idx),
            addend: 0,
        },
        UnitReloc {
            offset: 28,
            kind: RelocKind::PltStub,
            target: RelocTarget::HostRtSym(5),
            addend: 0,
        },
    ];
    let patched = img.hot_patch_atom(host, "main", 64, d2, Some(valid_relocs))?;
    assert_eq!(patched.atom_index, m_idx);
    assert_eq!(patched.patched_relocs, 4);
    assert_eq!(patched.lld_invocations, 0);

    assert!(matches!(
        img.hot_patch_atom(host, "no_such_fn", 32, d2, None),
        Err(UnitImageError::UnknownAtom { .. })
    ));
    let huge = img.atoms[m_idx].capacity + 64;
    assert!(matches!(
        img.hot_patch_atom(host, "main", huge, d2, None),
        Err(UnitImageError::SlotOverflow { .. })
    ));

    let bad_cases = [
        UnitReloc {
            offset: 62,
            kind: RelocKind::X86Abs64,
            target: RelocTarget::LocalAtom(h_idx),
            addend: 0,
        },
        UnitReloc {
            offset: 8,
            kind: RelocKind::X86Pc32,
            target: RelocTarget::LocalAtom(9999),
            addend: 0,
        },
        UnitReloc {
            offset: 8,
            kind: RelocKind::PltStub,
            target: RelocTarget::HostRtSym(9999),
            addend: 0,
        },
        UnitReloc {
            offset: 8,
            kind: RelocKind::X86Pc32,
            target: RelocTarget::LocalAtom(h_idx),
            addend: i64::MAX / 2,
        },
        UnitReloc {
            offset: 8,
            kind: RelocKind::ArmCall26,
            target: RelocTarget::LocalAtom(h_idx),
            addend: 1, // unaligned disp & 3 != 0
        },
    ];
    for bad in bad_cases {
        assert!(
            img.hot_patch_atom(host, "main", 64, d2, Some(vec![bad]))
                .is_err()
        );
    }

    img.atoms[m_idx].size = img.atoms[m_idx].capacity + 1;
    assert!(matches!(
        img.fast_dev_link(host),
        Err(UnitImageError::SlotOverflow { .. })
    ));
    Ok(())
}

#[test]
fn doc_site_workspace_trust_box_and_verify_closure() -> TestRes {
    let tmp = TempDirGuard::new("doc_closure")?;
    let src_dir = tmp.path().join("src");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&src_dir)?;

    let mod_src = concat!(
        "//! Module doc with [missing_mod_link] and {@eval 10 + 5}.\n",
        "//! ```zed\n",
        "//! main() = 1;\n",
        "//! ```\n",
        "@foreign(\"libm\", \"sin\")\n",
        "c_sin: (x: f64) -> f64;\n",
        "@foreign struct RawHandle { fd: int }\n",
        "/// Pure helper.\n",
        "/// ## Params\n",
        "/// - `a`: first arg\n",
        "/// - `bb`: bogus param close to `b`\n",
        "/// ## Type Params\n",
        "/// - `T`: bogus tparam\n",
        "/// Directives: {@link c_sin} {@link bogus_sym} {@bogus x} {@eval 1 + \"bad\"} {@unclosed\n",
        "/// ```zed\n",
        "/// add_two(2, 3)\n",
        "/// ```\n",
        "/// ```zed\n",
        "/// main() = 1 + \"oops\"; // ✗\n",
        "/// ```\n",
        "/// ```zed\n",
        "/// main() = 42; // ✗\n",
        "/// ```\n",
        "/// ```zed\n",
        "/// broken_fn_xyz()\n",
        "/// ```\n",
        "@cryptosafe\n",
        "@requires(Stdio)\n",
        "@cap(\"Fs\")\n",
        "add_two(a: int, b: int) -> int | #overflow = a + b;\n",
        "/// Entry taking MainArgs.\n",
        "run_cli(args: MainArgs) -> int {\n",
        "  _ = c_sin(1.0);\n",
        "  _ = stdout;\n",
        "  stdout <- \"hi\";\n",
        "  stdout.out <- \"hi\";\n",
        "  nested() -> int = 1;\n",
        "  0\n",
        "}\n",
        "/// Multi-line main to exercise scoped fence stripping.\n",
        "main() -> int {\n",
        "  add_two(1, 2)\n",
        "}\n",
    );
    let file_path = src_dir.join("trust_mod.zed");
    fs::write(&file_path, mod_src)?;

    let ws = extract_doc_workspace(&file_path, DocSiteConfig::default())?;
    assert!(ws.total_items() >= 3);
    let build_rep = build_doc_site(&file_path, &out_dir, DocSiteConfig::default())?;
    assert!(build_rep.modules >= 1);

    let pure_tb = DocTrustBoundary::default();
    assert!(pure_tb.is_pure_closed());
    let mut tb_html = String::new();
    render_trust_boundary_html(&mut tb_html, "pure", &pure_tb);
    assert!(tb_html.contains("none (pure)"));
    let mut tb_md = String::new();
    render_trust_boundary_markdown(&mut tb_md, "pure", &pure_tb);
    assert!(tb_md.contains("Trust-Boundary Summary (pure)"));

    let m = &ws.modules[0];
    assert!(!m.trust_boundary.is_pure_closed());
    assert!(m.trust_boundary.cryptosafe);
    let md = render_module_markdown(m);
    assert!(md.contains("Trust-Boundary Summary (module)"));
    assert!(md.contains("@cryptosafe"));
    assert!(md.contains("libm::sin"));

    let runnable = collect_runnable_zed_fences(m);
    assert!(!runnable.is_empty());
    let test_rep = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    assert!(!test_rep.errors.is_empty());
    for err in &test_rep.errors {
        let line = format_doc_issue(err);
        assert!(line.contains(&err.message));
    }
    let no_sug = format_doc_issue(&DocIssue {
        module: "m".to_owned(),
        item: "f".to_owned(),
        kind: DocIssueKind::FenceError,
        message: "boom".to_owned(),
        suggestion: None,
    });
    assert_eq!(no_sug, "[m::f] boom");

    let law_src = concat!(
        "/// Struct doc.\n",
        "/// ## Fields\n",
        "/// - `xx`: typo for `x`\n",
        "struct Boxed { x: int }\n",
        "/// Interface with law.\n",
        "interface Ring {\n",
        "  /// Law doc with [missing_law_link] and {@eval 1 + 1}.\n",
        "  law id(a: int) = a == a,\n",
        "}\n",
    );
    let lm = extract_doc_module_source(
        "p",
        "law_mod",
        "law_mod.zed",
        law_src,
        DocSiteConfig::default(),
    )?;
    let lws = DocWorkspace::from_modules(vec![lm]);
    let lrep = verify_doc_workspace(&lws, SyntaxMode::DotAssign)?;
    assert!(
        lrep.errors
            .iter()
            .any(|e| e.kind == DocIssueKind::UnknownField)
    );
    Ok(())
}
