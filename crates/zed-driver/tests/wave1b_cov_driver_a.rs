//! Wave 1B coverage tests for `zed-driver` Cluster A (`lsp_session`, `lsp_session/*`,
//! and `incremental_session`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::Digest;
use zed_syntax::SyntaxMode;

use zed_driver::incremental_session::{
    IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
    verify_certified_zir_cone,
};
use zed_driver::live_eval::LivePatchCap as ExecPatchCap;
use zed_driver::live_patch::LivePatchCap;
use zed_driver::lsp_session::features::{
    InlayFactKind, build_hover_info, collect_inlay_facts, line_col_to_byte_offset, lookup_span_at,
};
use zed_driver::lsp_session::tokens::collect_semantic_tokens;
use zed_driver::lsp_session::unit_image::{
    PatchableUnitImage, PrelinkedHostImage, RelocKind, RelocTarget, UnitReloc,
};
use zed_driver::lsp_session::watch::{WatchProbeResult, WatchProbeStatus, eval_pure_watch_probes};
use zed_driver::lsp_session::{LspSessionConfig, LspWorkspaceSession};
use zed_driver::{CompileConfig, PackageConfig, compile_source_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
static DA_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_drv_w1ba_{tag}_{}_{}",
            std::process::id(),
            DA_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn lsp_session_live_ops_close_reopen_and_dirty_cone_edges() -> TestRes {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    assert_eq!(sess.host_image().compiler_sym_count, 0);
    assert_eq!(sess.live_engine().code.len(), 0);

    // Unknown URI errors & empty query responses
    assert!(sess.fast_dev_link_unit("file:///ghost.zed").is_err());
    assert!(sess.hover("file:///ghost.zed", 0, 0).is_none());
    assert!(sess.goto_definition("file:///ghost.zed", 0, 0).is_none());
    assert!(sess.semantic_tokens("file:///ghost.zed").is_empty());
    assert!(sess.watch_probes("file:///ghost.zed").is_empty());
    assert!(sess.inlay_facts("file:///ghost.zed").is_empty());
    assert!(!sess.close_unit("file:///ghost.zed"));
    assert!(sess.invoke_live_function("missing_fn", &[]).is_err());

    // live_patch_function denied without caps, then denied with only patch_cap, then unknown URI
    assert!(sess.live_patch_function("file:///a.zed", "f").is_err());
    let cfg_half = LspSessionConfig {
        live_patch_cap: Some(LivePatchCap::new(zed_rt::PortCaps::stdio(), true)),
        ..LspSessionConfig::default()
    };
    let mut sess_half = LspWorkspaceSession::new(cfg_half);
    assert!(sess_half.live_patch_function("file:///a.zed", "f").is_err());

    sess.enable_live_patch(
        LivePatchCap::new(zed_rt::PortCaps::stdio(), true),
        ExecPatchCap::new(1, "cov-eval"),
    );
    assert!(sess.live_patch_function("file:///ghost.zed", "f").is_err());

    // Open chain a -> b -> c + closed unit d; edit a's interface -> 2-hop dirty cone propagation
    let src_a1 = "/// Adds one.\nhelper(x: int) -> int = x + 1;\nmain() -> int = helper(2);\n";
    let src_b = "use_b(x: int) -> int = x + 10;\nmain() -> int = use_b(1);\n";
    let src_c = "use_c(x: int) -> int = x + 20;\nmain() -> int = use_c(1);\n";
    let _ = sess.open_unit("file:///a.zed", src_a1, &[])?;
    // Opening same URI again routes through apply_unit_edit (SourceIdentical)
    let dup = sess.open_unit("file:///a.zed", src_a1, &[])?;
    assert_eq!(dup.units_recompiled, 0);
    // apply_unit_edit on unseen URI routes through open_unit
    let _ = sess.apply_unit_edit("file:///unseen.zed", src_b)?;
    let _ = sess.open_unit("file:///b.zed", src_b, &["file:///a.zed"])?;
    let _ = sess.open_unit("file:///c.zed", src_c, &["file:///b.zed"])?;
    let _ = sess.open_unit("file:///d.zed", src_c, &["file:///a.zed"])?;
    assert!(sess.close_unit("file:///d.zed"));

    // Edit with mismatched atom count (adds second helper) & multi-atom edits exercising try_hot_patch_slot_image
    let src_a2 = "helper(x: int) -> int = x + 2;\nextra(y: int) -> int = y * 2;\nmain() -> int = helper(extra(2));\n";
    let rep2 = sess.apply_unit_edit("file:///a.zed", src_a2)?;
    assert!(!rep2.downstream_recompiled.is_empty());

    let src_a3 = "renamed(x: int) -> int = x + 2;\nextra(y: int) -> int = y * 3;\nmain() -> int = renamed(extra(3));\n";
    let _ = sess.apply_unit_edit("file:///a.zed", src_a3)?;

    let src_a4 = "renamed(x: int) -> int = x + 99;\nextra(y: int) -> int = y * 99;\nmain() -> int = renamed(extra(3));\n";
    let _ = sess.apply_unit_edit("file:///a.zed", src_a4)?;

    // Live patch + hover + inlay facts + close unit with both deps & rev_deps
    let _lp = sess.live_patch_function("file:///a.zed", "renamed")?;
    let _ = sess.hover("file:///a.zed", 0, 0);
    let _ = sess.inlay_facts("file:///a.zed");
    assert!(sess.close_unit("file:///b.zed"));
    assert!(sess.close_unit("file:///a.zed"));
    assert!(sess.close_unit("file:///c.zed"));
    Ok(())
}

#[test]
fn lsp_watch_features_tokens_and_unit_image_cover_all_branches() -> TestRes {
    // 1. watch.rs: empty probes, Legacy (int/bool/str/unit/tuple/error/capDenied), DotAssign (ok/err/impure)
    let mut cache = BTreeMap::new();
    assert!(
        eval_pure_watch_probes(
            "main() -> int = 1;\n",
            Digest::ZERO,
            &mut cache,
            SyntaxMode::Legacy
        )
        .is_empty()
    );
    let src_legacy = r#"
helper(x: int) -> int = x + 1;
spin(n: int) -> int = if n <= 0 then 0 else spin(n - 1);
main() -> int {
    local a = helper(1);
    a
};
//> 42
//> true
//> "hi"
//> ()
//> (1, 2)
//> unbound_ident_xyz
//> readFile("nope")
//> spin(50000)
"#;
    let res_leg = eval_pure_watch_probes(src_legacy, Digest::ZERO, &mut cache, SyntaxMode::Legacy);
    assert_eq!(res_leg.len(), 8);
    let res_leg_hit =
        eval_pure_watch_probes(src_legacy, Digest::ZERO, &mut cache, SyntaxMode::Legacy);
    assert!(res_leg_hit.iter().all(|r| r.cache_hit));

    let mut cache_dot = BTreeMap::new();
    let src_dot = "f(x: int) -> int = x + 1;\nmain() -> int = f(1);\n//> f(5)\n//> bad syntax (\n//> now() else _ -> 0\n";
    let res_dot =
        eval_pure_watch_probes(src_dot, Digest::ZERO, &mut cache_dot, SyntaxMode::DotAssign);
    assert_eq!(res_dot.len(), 3);

    // 2. features.rs + tokens.rs: InlayFactKind::as_str, line_col_to_byte_offset past EOF/EOL,
    //    struct/type/method/atom/string/annot/failure-atom hover & inlay & semantic tokens
    for k in [
        InlayFactKind::Type,
        InlayFactKind::FailProp,
        InlayFactKind::LiveSlot,
        InlayFactKind::WatchProbe,
    ] {
        assert!(!k.as_str().is_empty());
    }
    let rich_src = r#"/// Point struct.
struct Pt { x: int, y: int }
struct Wrap(T) { inner: T }
type Alias = int;
const_v: int = 3;
@pure
safe_div(a: int, b: int) -> int | #divByZero = a div b;
sum(p: Pt) -> int = p.x + p.y;
label_s() -> String = "hello";
main() -> int = {
    p = Pt(x: 1, y: 2);
    p.sum() + abs(const_v) + (safe_div(4, 2) else #divByZero -> 0)
};
"#;
    assert_eq!(
        line_col_to_byte_offset(rich_src, 999, 0) as usize,
        rich_src.len()
    );
    assert!(line_col_to_byte_offset("abc\ndef", 0, 99) >= 3);
    let unit = compile_source_with_mode(
        "rich.zed",
        rich_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let toks = collect_semantic_tokens(rich_src, &unit);
    assert!(!toks.is_empty());
    assert!(collect_semantic_tokens("\"unterminated", &unit).is_empty());

    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    sess.enable_live_patch(
        LivePatchCap::new(zed_rt::PortCaps::stdio(), true),
        ExecPatchCap::new(1, "e"),
    );
    let _ = sess.open_unit("file:///rich.zed", rich_src, &[])?;
    let _ = sess.live_patch_function("file:///rich.zed", "safe_div")?;
    let _ = sess.hover("file:///rich.zed", 1, 8);
    let _ = sess.hover("file:///rich.zed", 6, 2);
    let _ = sess.goto_definition("file:///rich.zed", 11, 15);
    let synth_watches = vec![
        WatchProbeResult {
            line: 0,
            expr: "1".to_owned(),
            cache_key: Digest::ZERO,
            cache_hit: false,
            status: WatchProbeStatus::RejectedImpure {
                reason: "#capDenied".to_owned(),
            },
        },
        WatchProbeResult {
            line: 1,
            expr: "x".to_owned(),
            cache_key: Digest::ZERO,
            cache_hit: false,
            status: WatchProbeStatus::EvalError {
                reason: "err".to_owned(),
            },
        },
    ];
    let hints = collect_inlay_facts(&unit, &[], sess.live_engine(), &synth_watches);
    assert_eq!(hints.len(), 2);
    let _ = lookup_span_at(&[], 0);
    let _ = build_hover_info(
        &zed_driver::lsp_session::features::SpanFactEntry {
            start_byte: 0,
            end_byte: 4,
            line: 0,
            col: 0,
            name: "safe_div".to_owned(),
            kind: "function",
            inferred_type: Some("int | #divByZero".to_owned()),
            failure_atoms: vec!["#divByZero".to_owned()],
            def_line: 0,
            def_col: 0,
            def_start_byte: 0,
            def_end_byte: 4,
            is_def: true,
            foreign_abi: None,
        },
        sess.live_engine(),
        &[],
    );

    // 3. unit_image.rs: direct calls, ArmCall26, X86Abs64, overflow, bad reloc target, bad host
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let mut img = PatchableUnitImage::from_zir(
        "file:///rich.zed",
        &elab.module,
        &unit.interner,
        unit.sources.get(unit.file_id),
    );
    let host = PrelinkedHostImage::default();
    assert!(img.fast_dev_link(host).is_ok());
    let bad_host = PrelinkedHostImage {
        compiler_sym_count: 1,
        ..host
    };
    assert!(img.fast_dev_link(bad_host).is_err());
    assert!(
        img.hot_patch_atom(bad_host, "main", 16, Digest::ZERO, None)
            .is_err()
    );
    assert!(
        img.hot_patch_atom(host, "unknown_atom", 16, Digest::ZERO, None)
            .is_err()
    );
    assert!(
        img.hot_patch_atom(host, "main", 999_999, Digest::ZERO, None)
            .is_err()
    );

    // Exercise X86Abs64 ok, ArmCall26 ok & misaligned overflow, X86Pc32 overflow, invalid targets, OOB reloc
    let ok_relocs = vec![
        UnitReloc {
            offset: 0,
            kind: RelocKind::X86Abs64,
            target: RelocTarget::HostRtSym(0),
            addend: 0,
        },
        UnitReloc {
            offset: 8,
            kind: RelocKind::ArmCall26,
            target: RelocTarget::LocalAtom(0),
            addend: 0,
        },
    ];
    assert!(
        img.hot_patch_atom(host, "main", 64, Digest::ZERO, Some(ok_relocs))
            .is_ok()
    );
    assert!(
        img.hot_patch_atom(
            host,
            "main",
            64,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 62,
                kind: RelocKind::X86Pc32,
                target: RelocTarget::HostRtSym(0),
                addend: 0,
            }])
        )
        .is_err()
    );
    assert!(
        img.hot_patch_atom(
            host,
            "main",
            64,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 0,
                kind: RelocKind::X86Pc32,
                target: RelocTarget::LocalAtom(999),
                addend: 0,
            }])
        )
        .is_err()
    );
    assert!(
        img.hot_patch_atom(
            host,
            "main",
            64,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 0,
                kind: RelocKind::X86Pc32,
                target: RelocTarget::HostRtSym(999),
                addend: 0,
            }])
        )
        .is_err()
    );
    assert!(
        img.hot_patch_atom(
            host,
            "main",
            64,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 0,
                kind: RelocKind::X86Pc32,
                target: RelocTarget::HostRtSym(0),
                addend: i64::MAX / 2,
            }])
        )
        .is_err()
    );
    assert!(
        img.hot_patch_atom(
            host,
            "main",
            64,
            Digest::ZERO,
            Some(vec![UnitReloc {
                offset: 0,
                kind: RelocKind::ArmCall26,
                target: RelocTarget::HostRtSym(0),
                addend: 1,
            }])
        )
        .is_err()
    );
    if let Some(a0) = img.atoms.first_mut() {
        a0.size = a0.capacity + 16;
    }
    assert!(img.fast_dev_link(host).is_err());
    Ok(())
}

#[test]
fn incremental_session_workspace_errors_and_lifecycle_edges() -> TestRes {
    let tmp = TmpDir::new("inc")?;
    let bad_file = tmp.0.join("bad_ws.zed");
    fs::write(&bad_file, "main( -> broken\n")?;
    assert!(
        IncrementalWorkspaceSession::from_workspace_file(
            &bad_file,
            PackageConfig::default(),
            IncrementalSessionConfig::default(),
        )
        .is_err()
    );

    let (mut inc, _w0) = IncrementalWorkspaceSession::from_units(
        vec![IncrementalUnitInput {
            name: "u0".to_owned(),
            source: "f(x: int) -> int = x + 1;\n".to_owned(),
            deps: Vec::new(),
        }],
        IncrementalSessionConfig::default(),
    )?;
    assert!(inc.verify_rank_consistency());
    assert_eq!(inc.unit_count(), 1);
    assert_eq!(inc.snapshots().len(), 1);
    assert!(inc.snapshot("u0").is_some());
    assert!(inc.live_heap_objects() >= 1);
    let _st = inc.stats();
    assert!(inc.apply_edits(&[("ghost", "f() = 1;")]).is_err());
    assert!(
        inc.apply_edits(&[
            ("u0", "f(x: int) -> int = x;"),
            ("u0", "f(x: int) -> int = x;")
        ])
        .is_err()
    );
    let _ = inc.apply_edits(&[("u0", "f( -> broken syntax\n")]);
    let _released = inc.close()?;

    let unit = compile_source_with_mode(
        "cert_cone.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let elab = unit.elaborated().ok_or("missing elab")?;
    let cert = zed_verify::TraceOrderCert::new(
        zed_zir::alpha_hash_module(&elab.module, &unit.interner)?,
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let g = verify_certified_zir_cone(&elab.module, &cert, &unit.interner)?;
    assert!(g.verify_all_edge_ranks());
    Ok(())
}
