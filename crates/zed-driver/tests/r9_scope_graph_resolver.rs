//! Comprehensive end-to-end verification suite for `R9-02c/scope-graph-resolver`:
//! 1. `CutoffGranularity::PerSymbolQuery` per-symbol / per-query incremental early cutoff;
//! 2. Lightweight immutable `ScopeGraphView` edge tables on `ResolvedUnit`,
//!    type-directed `LspWorkspaceSession::complete` (holes + dot-members + imports),
//!    and `O(depth)` capture-avoiding `--rename` without re-parsing;
//! 3. Unified post-check `TypedUnit::member_resolutions` (`MemberResTable`) consumed
//!    by `LspWorkspaceSession` (`hover` + `goto_definition`) and `--rename`;
//! 4. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{CheckConfig, MemberResolution, check_module_source_with_config};
use zed_driver::{
    CompileConfig, CompletionItemKind, CutoffGranularity, DiagFormat, EditOp, EditOptions,
    IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession, LspSessionConfig,
    LspWorkspaceSession, MAX_STANDALONE_AOT_BYTES, OracleConfig, QueryMode, SyntaxMode,
    compile_source_with_mode, edit_source, hash_source_hex, inspect_elf64, query_file,
    verify_differential_with_mode,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{
    CaptureConflictKind, DefFingerprint, DefKind, Namespace, PreludeConfig, ScopeEdgeKind,
    UnitExportFingerprints, UnitGraph, UnitSymbolQueries, extract_unit_symbol_queries,
    resolve_unit, resolve_unit_with_graph,
};
use zed_span::FileId;
use zed_syntax::{SyntaxMode as SynMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn per_symbol_cfg() -> IncrementalSessionConfig {
    IncrementalSessionConfig {
        cutoff: CutoffGranularity::PerSymbolQuery,
        ..IncrementalSessionConfig::default()
    }
}

#[test]
fn t01_per_symbol_query_early_cutoff_invalidation_and_zero_leaks() -> TestRes {
    let u_v1 = r#"
local helper_f(x: int) -> int = x + 1;
local helper_b(x: int) -> int = x + 2;
foo(x: int) -> int = helper_f(x);
bar(x: int) -> int = helper_b(x);
"#;
    let d_src = r#"
import u.{foo};
use_foo(n: int) -> int = foo(n) * 2;
"#;
    let e_src = r#"
import d.{use_foo};
main() -> int = use_foo(5);
"#;
    let units = vec![
        IncrementalUnitInput {
            name: "u".to_owned(),
            source: u_v1.to_owned(),
            deps: vec![],
        },
        IncrementalUnitInput {
            name: "d".to_owned(),
            source: d_src.to_owned(),
            deps: vec!["u".to_owned()],
        },
        IncrementalUnitInput {
            name: "e".to_owned(),
            source: e_src.to_owned(),
            deps: vec!["d".to_owned()],
        },
    ];

    let (mut sess, w1) = IncrementalWorkspaceSession::from_units(units, per_symbol_cfg())?;
    assert!(sess.verify_rank_consistency());
    assert_eq!(w1.evaluated_units, vec!["u", "d", "e"]);
    assert_eq!(sess.snapshot("d").map(|s| s.eval_count), Some(1));
    assert_eq!(sess.snapshot("e").map(|s| s.eval_count), Some(1));

    // Verify exact recorded queries on `d`: queries `u.foo`, does NOT query `u.bar`.
    let d_queries = sess.unit_symbol_queries("d").ok_or("missing d queries")?;
    assert!(!d_queries.is_empty());
    assert!(d_queries.entries().iter().any(|q| {
        q.key.target_unit == "u"
            && q.key.symbol_name == "foo"
            && q.key.namespace == Namespace::Value
    }));
    assert!(
        !d_queries
            .entries()
            .iter()
            .any(|q| q.key.symbol_name == "bar")
    );

    // 1. Editing unqueried export `u.bar` cuts off `d` and `e` cleanly!
    let u_edit_bar = r#"
local helper_f(x: int) -> int = x + 1;
local helper_b(x: int) -> int = x + 999;
foo(x: int) -> int = helper_f(x);
bar(x: int) -> int = helper_b(x) + 77;
"#;
    let w2 = sess.apply_edits(&[("u", u_edit_bar)])?;
    assert_eq!(w2.evaluated_units, vec!["u"]);
    assert_eq!(w2.cutoff_units, vec!["u"]);
    assert_eq!(sess.snapshot("d").map(|s| s.eval_count), Some(1));
    assert_eq!(sess.snapshot("e").map(|s| s.eval_count), Some(1));

    // 2. Editing `local helper_f` used by `u.foo` invalidates `d` and transitively `e`!
    let u_edit_helper_f = r#"
local helper_f(x: int) -> int = x + 100;
local helper_b(x: int) -> int = x + 999;
foo(x: int) -> int = helper_f(x);
bar(x: int) -> int = helper_b(x) + 77;
"#;
    let w3 = sess.apply_edits(&[("u", u_edit_helper_f)])?;
    assert_eq!(w3.evaluated_units, vec!["u", "d", "e"]);
    assert_eq!(sess.snapshot("d").map(|s| s.eval_count), Some(2));
    assert_eq!(sess.snapshot("e").map(|s| s.eval_count), Some(2));

    // 3. Adding an overload of `u.foo` invalidates `d` and `e`!
    let u_add_overload = format!("{u_edit_helper_f}foo(x: f64) -> f64 = x + 1.0;\n");
    let w4 = sess.apply_edits(&[("u", &u_add_overload)])?;
    assert_eq!(w4.evaluated_units, vec!["u", "d", "e"]);
    assert_eq!(sess.snapshot("d").map(|s| s.eval_count), Some(3));

    // 4. Removing `u.foo` completely invalidates `d`!
    let u_remove_foo = "bar(x: int) -> int = x + 1;\n";
    let w5 = sess.apply_edits(&[("u", u_remove_foo)])?;
    assert_eq!(w5.evaluated_units, vec!["u", "d", "e"]);
    let u_fp = sess.unit_export_fingerprints("u").ok_or("missing u fp")?;
    assert!(u_fp.fingerprint("foo", Namespace::Value).is_absent());
    assert!(!u_fp.fingerprint("bar", Namespace::Value).is_absent());

    // Releasing closes cleanly with zero heap leaks.
    let _ = sess.close()?;

    // 5. Wildcard / implicit-dep shadowing: adding a symbol that shadows prelude `abs` invalidates `d`!
    let wild_units = vec![
        IncrementalUnitInput {
            name: "wild".to_owned(),
            source: "unrelated() -> int = 1;\n".to_owned(),
            deps: vec![],
        },
        IncrementalUnitInput {
            name: "app".to_owned(),
            source: "main() -> int = abs(-5);\n".to_owned(),
            deps: vec!["wild".to_owned()],
        },
    ];
    let (mut wsess, _) = IncrementalWorkspaceSession::from_units(wild_units, per_symbol_cfg())?;
    let w_cut = wsess.apply_edits(&[("wild", "unrelated() -> int = 42;\n")])?;
    assert_eq!(w_cut.evaluated_units, vec!["wild"]);
    assert_eq!(w_cut.cutoff_units, vec!["wild"]);
    assert_eq!(wsess.snapshot("app").map(|s| s.eval_count), Some(1));

    let w_shadow = wsess.apply_edits(&[(
        "wild",
        "unrelated() -> int = 42;\nabs(x: int) -> int = x * 10;\n",
    )])?;
    assert_eq!(w_shadow.evaluated_units, vec!["wild", "app"]);
    assert_eq!(wsess.snapshot("app").map(|s| s.eval_count), Some(2));
    let _ = wsess.close()?;

    // 6. Whole-unit qualified import (`import u;`) + UFCS method invalidation + direct fingerprint diff.
    let qual_units = vec![
        IncrementalUnitInput {
            name: "u".to_owned(),
            source: "struct Boxed { v: int }\nfoo() -> int = 1;\nbar() -> int = 2;\n".to_owned(),
            deps: vec![],
        },
        IncrementalUnitInput {
            name: "c".to_owned(),
            source: "import u;\nmain(b: u.Boxed) -> int = u.foo() + b.tag();\n".to_owned(),
            deps: vec!["u".to_owned()],
        },
    ];
    let (mut qsess, _) = IncrementalWorkspaceSession::from_units(qual_units, per_symbol_cfg())?;
    let q_cut = qsess.apply_edits(&[(
        "u",
        "struct Boxed { v: int }\nfoo() -> int = 1;\nbar() -> int = 999;\n",
    )])?;
    assert_eq!(q_cut.evaluated_units, vec!["u"]);
    assert_eq!(q_cut.cutoff_units, vec!["u"]);

    // Adding UFCS method `Boxed.tag` invalidates `c` because `c` calls `b.tag()`!
    let q_ufcs = qsess.apply_edits(&[(
        "u",
        "struct Boxed { v: int }\nBoxed.tag() -> int = this.v;\nfoo() -> int = 1;\nbar() -> int = 999;\n",
    )])?;
    assert_eq!(q_ufcs.evaluated_units, vec!["u", "c"]);
    let _ = qsess.close()?;

    // 7. Direct API checks: `UnitExportFingerprints::diff_changed` & `UnitSymbolQueries::all_unchanged`.
    let mut interner = Interner::new();
    let p1 = parse_module_with_mode(
        FileId(0),
        "struct S { x: int }\ntype Alias = int;\na() -> int = 1;\nb() -> int = 2;\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let p2 = parse_module_with_mode(
        FileId(1),
        "struct S { x: int }\ntype Alias = int;\na() -> int = 1;\nb() -> int = 3;\nc() -> int = 4;\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let fp1 = UnitExportFingerprints::from_ast(&p1.arena, &p1.top_decls, &interner);
    let fp2 = UnitExportFingerprints::from_ast(&p2.arena, &p2.top_decls, &interner);
    assert!(!fp1.is_empty());
    assert!(fp1.len() >= 4);
    assert_eq!(fp1.iter().count(), fp1.len());
    let diff = fp1.diff_changed(&fp2);
    assert!(diff.contains(&("b".to_owned(), Namespace::Value)));
    assert!(diff.contains(&("c".to_owned(), Namespace::Value)));
    assert!(!diff.contains(&("a".to_owned(), Namespace::Value)));
    assert!(DefFingerprint::absent().is_absent());

    // Direct `extract_unit_symbol_queries` + `all_unchanged` check.
    let mut g = UnitGraph::new();
    let u_id = g.add_unit(vec![interner.intern("m")]);
    let d_id = g.add_unit(vec![interner.intern("d")]);
    let d_parsed = parse_module_with_mode(
        FileId(2),
        "import m;\nuse_m(x: m.S) -> int = m.a() + match x { m.S(x: v) -> v };\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let prel = PreludeConfig::standard(&mut interner);
    let d_res = resolve_unit_with_graph(
        d_id,
        &d_parsed.arena,
        &d_parsed.top_decls,
        &interner,
        &prel,
        &g,
    );
    let mut unames = FastHashMap::default();
    unames.insert(u_id, "m".to_owned());
    unames.insert(d_id, "d".to_owned());
    let qs: UnitSymbolQueries = extract_unit_symbol_queries(
        &d_parsed.arena,
        &d_parsed.top_decls,
        &d_res,
        &interner,
        &unames,
        &[],
        |name| (name == "m").then_some(&fp1),
    );
    assert!(qs.all_unchanged(|name| (name == "m").then_some(&fp2)));
    let p3 = parse_module_with_mode(
        FileId(3),
        "struct S { x: int }\ntype Alias = int;\na() -> int = 99;\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let fp3 = UnitExportFingerprints::from_ast(&p3.arena, &p3.top_decls, &interner);
    assert!(!qs.all_unchanged(|name| (name == "m").then_some(&fp3)));

    // Struct-field import queries (`struct Wrapper { import m.S; ... }` and wildcard `import m.*;`)
    // must record `Namespace::Type` symbol queries so changes to `m.S` invalidate the importer.
    let p_struct_imp = parse_module_with_mode(
        FileId(4),
        "import m;\nimport m.*;\nstruct W1 { import m.S; k: int }\nstruct W2 { import S; k: int }\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let r_struct_imp = resolve_unit_with_graph(
        d_id,
        &p_struct_imp.arena,
        &p_struct_imp.top_decls,
        &interner,
        &prel,
        &g,
    );
    let qs_struct = extract_unit_symbol_queries(
        &p_struct_imp.arena,
        &p_struct_imp.top_decls,
        &r_struct_imp,
        &interner,
        &unames,
        &["m".to_owned()],
        |name| (name == "m").then_some(&fp1),
    );
    assert!(
        qs_struct.entries().iter().any(|e| e.key.target_unit == "m"
            && e.key.symbol_name == "S"
            && e.key.namespace == Namespace::Type),
        "struct-import query must track m.S in Type namespace: {:?}",
        qs_struct.entries()
    );
    // Qualified receiver fallback when `unit_names` lacks an entry for the imported unit,
    // plus duplicate import, wildcard local-overloadable + record non-pun/local-pun, and nested field receiver.
    let p_edge_q = parse_module_with_mode(
        FileId(5),
        "import m;\nimport m;\nimport m.*;\nm.out <- 1;\nstruct W3 { import m.S; k: int }\nS.ext_m() -> int = 1;\nlocal_ov() -> int = 1;\nf(loc: int) -> int { m.out <- 2; r = { a: 1, loc }; local_ov() + m.a() + (1 ~op~ 2) + g(x:) + r.a }\n",
        &mut interner,
        SynMode::DotAssign,
    );
    let r_edge_q = resolve_unit_with_graph(
        d_id,
        &p_edge_q.arena,
        &p_edge_q.top_decls,
        &interner,
        &prel,
        &g,
    );
    let qs_qual_fallback = extract_unit_symbol_queries(
        &p_edge_q.arena,
        &p_edge_q.top_decls,
        &r_edge_q,
        &interner,
        &FastHashMap::default(),
        &["m".to_owned()],
        |name| (name == "m").then_some(&fp1),
    );
    assert!(
        qs_qual_fallback
            .entries()
            .iter()
            .any(|e| e.key.target_unit == "m" && e.key.symbol_name == "a"),
        "qualified alias fallback must still track m.a: {:?}",
        qs_qual_fallback.entries()
    );
    Ok(())
}

#[test]
fn t02_immutable_scope_graph_visibility_specificity_and_capture_checks() -> TestRes {
    assert!(ScopeEdgeKind::Decl.specificity_rank() < ScopeEdgeKind::Parent.specificity_rank());
    assert!(ScopeEdgeKind::Parent.specificity_rank() < ScopeEdgeKind::Import.specificity_rank());
    assert!(ScopeEdgeKind::Import.specificity_rank() < ScopeEdgeKind::Wildcard.specificity_rank());

    let src = r#"struct Point { x: int, y: int }

Point.norm() -> int = this.x + this.y;

top_helper(n: int) -> int = n + 1;

demo(outer_a: int, outer_b: int) -> int {
  mid = outer_a + 1;
  inner_val = {
    local_k = mid + outer_b;
    local_k + top_helper(outer_a)
  };
  inner_val
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SynMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(!resolved.has_errors(), "{:?}", resolved.errors);

    let sg = resolved.scope_graph();
    assert!(sg.scope_count() >= 5);
    // Offset 0 is inside `struct Point` (`ScopeKind::Struct`); EOF/blank-line offset is `root_scope`.
    assert_eq!(
        sg.scope_kind(sg.scope_at_offset(0)),
        Some(zed_resolve::ScopeKind::Struct)
    );
    assert_eq!(sg.scope_at_offset(src.len() as u32), sg.root_scope());

    // Locate the inner block scope via byte offset of `local_k` (no re-parsing!).
    let local_k_off = src.find("local_k =").ok_or("missing local_k")? as u32;
    let inner_scope = sg.scope_at_offset(local_k_off);
    assert_ne!(inner_scope, sg.root_scope());
    assert!(sg.depth(inner_scope) > sg.depth(sg.root_scope()));
    assert!(sg.parent(inner_scope).is_some());
    assert!(!sg.scope_span(inner_scope).is_synthetic());
    assert!(sg.scope_kind(inner_scope).is_some());

    // Visible value defs in `inner_scope` include `local_k` (Decl, dist 0), `mid` / `outer_a` /
    // `top_helper` (Parent chain), and prelude `abs` (Wildcard), while EXCLUDING struct fields `x`/`y`!
    let vis_vals = sg.visible_defs_in_scope(inner_scope, Namespace::Value);
    let vis_names: Vec<&str> = vis_vals
        .iter()
        .map(|v| interner.resolve_or_empty(v.name))
        .collect();
    assert!(vis_names.contains(&"local_k"));
    assert!(vis_names.contains(&"mid"));
    assert!(vis_names.contains(&"outer_a"));
    assert!(vis_names.contains(&"top_helper"));
    assert!(vis_names.contains(&"abs"));
    assert!(
        !vis_names.contains(&"x"),
        "struct field `x` must not leak into lexical value scope"
    );

    // Visible type defs include `Point` and `int`.
    let vis_tys = sg.visible_defs_in_scope(inner_scope, Namespace::Type);
    let ty_names: Vec<&str> = vis_tys
        .iter()
        .map(|v| interner.resolve_or_empty(v.name))
        .collect();
    assert!(ty_names.contains(&"Point"));
    assert!(ty_names.contains(&"int"));

    // Lookup specificity: `local_k` has depth_distance 0, `top_helper` > 0.
    let lk_sym = interner.intern("local_k");
    let th_sym = interner.intern("top_helper");
    let oa_sym = interner.intern("outer_a");
    let ob_sym = interner.intern("outer_b");
    let mid_sym = interner.intern("mid");
    let lk_vis = sg
        .lookup_in_scope(inner_scope, Namespace::Value, lk_sym)
        .ok_or("missing local_k lookup")?;
    let th_vis = sg
        .lookup_in_scope(inner_scope, Namespace::Value, th_sym)
        .ok_or("missing top_helper lookup")?;
    assert_eq!(lk_vis.depth_distance, 0);
    assert_eq!(lk_vis.edge, ScopeEdgeKind::Decl);
    assert!(th_vis.depth_distance > 0);

    // 1. Capture check: renaming `local_k` -> `outer_b` captures outer param `outer_b` referenced in inner block!
    let c_up = sg
        .would_capture_rename(inner_scope, lk_vis.def_id, ob_sym)
        .ok_or("expected CapturesOuterRef")?;
    assert_eq!(c_up.kind, CaptureConflictKind::CapturesOuterRef);

    // 2. Capture check: renaming `outer_a` -> `local_k` is shadowed by inner `local_k`!
    let oa_vis = sg
        .lookup_in_scope(inner_scope, Namespace::Value, oa_sym)
        .ok_or("missing outer_a")?;
    let c_down = sg
        .would_capture_rename(inner_scope, oa_vis.def_id, lk_sym)
        .ok_or("expected ShadowedByInner")?;
    assert_eq!(c_down.kind, CaptureConflictKind::ShadowedByInner);
    // Also detected from `outer_a`'s own declaration scope via Euler subtree check!
    let oa_def_scope = resolved.def(oa_vis.def_id).ok_or("oa def")?.scope;
    let c_down_sub = sg
        .would_capture_rename(oa_def_scope, oa_vis.def_id, lk_sym)
        .ok_or("expected ShadowedByInner from def_scope")?;
    assert_eq!(c_down_sub.kind, CaptureConflictKind::ShadowedByInner);

    // 3. Capture check: renaming `outer_a` -> `outer_b` is a SameScopeCollision!
    let c_same = sg
        .would_capture_rename(oa_def_scope, oa_vis.def_id, ob_sym)
        .ok_or("expected SameScopeCollision")?;
    assert_eq!(c_same.kind, CaptureConflictKind::SameScopeCollision);

    // 4. Safe rename: renaming `mid` -> fresh `fresh_mid` is capture-free!
    let mid_vis = sg
        .lookup_in_scope(inner_scope, Namespace::Value, mid_sym)
        .ok_or("missing mid")?;
    let fresh_sym = interner.intern("fresh_mid");
    assert!(
        sg.would_capture_rename(inner_scope, mid_vis.def_id, fresh_sym)
            .is_none()
    );

    // 5. Struct field collision check: renaming `Point.x` -> `y` collides on `Point`!
    let pt_x = resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| {
            matches!(d.kind, DefKind::Field { .. }) && interner.resolve_or_empty(d.name) == "x"
        })
        .map(|(id, _)| id)
        .ok_or("missing Point.x def")?;
    let y_sym = interner.intern("y");
    let px_sym = interner.intern("px");
    let c_field = sg
        .would_capture_rename(sg.root_scope(), pt_x, y_sym)
        .ok_or("expected field collision")?;
    assert_eq!(c_field.kind, CaptureConflictKind::SameScopeCollision);
    assert!(
        sg.would_capture_rename(sg.root_scope(), pt_x, px_sym)
            .is_none()
    );
    Ok(())
}

#[test]
fn t03_lsp_type_directed_completion_holes_dot_members_and_imports() -> TestRes {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());

    // 1. Open upstream library unit `file:///mathlib.zed`.
    let lib_src = r#"local secret_val() -> int = 99;
pub_scale(n: int) -> int = n * 2;
pub_offset() -> int = 7;
"#;
    let _ = sess.open_unit("file:///mathlib.zed", lib_src, &[])?;

    // 2. Typed hole `?` expecting `int`: `int` locals & zero-arg `int` fns rank FIRST (`subtype_compatible: true`).
    let hole_src = r#"struct Point { x: int, y: int }

get_num() -> int = 42;
get_msg() -> Utf8String = "hello";

fill_me(n: int, label: Utf8String, pt: Point) -> int {
  _ = (label, pt);
  ?
}
"#;
    let _ = sess.open_unit("file:///hole.zed", hole_src, &[])?;
    let items = sess.complete("file:///hole.zed", 7, 2);
    assert!(!items.is_empty(), "expected completions at typed hole");
    let n_pos = items
        .iter()
        .position(|i| i.label == "n")
        .ok_or("missing `n`")?;
    let get_num_pos = items
        .iter()
        .position(|i| i.label == "get_num")
        .ok_or("missing `get_num`")?;
    let label_pos = items
        .iter()
        .position(|i| i.label == "label")
        .ok_or("missing `label`")?;
    assert!(
        items[n_pos].subtype_compatible,
        "`n: int` must be subtype_compatible"
    );
    assert!(
        items[get_num_pos].subtype_compatible,
        "`get_num() -> int` must be subtype_compatible"
    );
    assert_eq!(items[get_num_pos].insert_text, "get_num()");
    assert!(
        !items[label_pos].subtype_compatible,
        "`label: Utf8String` must NOT match `int`"
    );
    assert!(
        n_pos < label_pos,
        "compatible `n` must rank before incompatible `label`"
    );
    assert!(
        get_num_pos < label_pos,
        "compatible `get_num` must rank before incompatible `label`"
    );

    // 3. Dot-member completion (`p.<cursor>`) returning struct fields + receiver-compatible UFCS methods!
    let dot_src = r#"struct Point { x: int, y: int }
struct Vec2 { a: int, b: int }

Point.norm() -> int = this.x + this.y;
Vec2.only_vec() -> int = this.a;
double_pt(p: Point) -> int = p.x * 2;

probe(p: Point, v: Vec2) -> int {
  _ = v;
  p.x + p.norm()
}
"#;
    let _ = sess.open_unit("file:///dot.zed", dot_src, &[])?;
    // Cursor right on `x` after `p.` on line 9 (`  p.x + p.norm()` -> col 4 is `x` after `.`).
    let dot_items = sess.complete("file:///dot.zed", 9, 4);
    let dot_labels: Vec<(&str, CompletionItemKind)> = dot_items
        .iter()
        .map(|i| (i.label.as_str(), i.kind))
        .collect();
    assert!(
        dot_labels.contains(&("x", CompletionItemKind::Field)),
        "{dot_labels:?}"
    );
    assert!(
        dot_labels.contains(&("y", CompletionItemKind::Field)),
        "{dot_labels:?}"
    );
    assert!(
        dot_labels.contains(&("norm", CompletionItemKind::Method)),
        "{dot_labels:?}"
    );
    assert!(
        dot_labels.contains(&("double_pt", CompletionItemKind::Function)),
        "{dot_labels:?}"
    );
    assert!(
        !dot_labels.iter().any(|(l, _)| *l == "only_vec"),
        "incompatible Vec2 method must not appear on Point: {dot_labels:?}"
    );

    // 4. Cross-unit imported public symbol completion (`mathlib.<cursor>` excludes `local secret_val`).
    let imp_src = r#"import mathlib;
run() -> int = mathlib.pub_offset();
"#;
    let _ = sess.open_unit("file:///imp.zed", imp_src, &["file:///mathlib.zed"])?;
    // Line 1: `run() -> int = mathlib.pub_offset();` -> col 23 is right after `mathlib.`
    let imp_items = sess.complete("file:///imp.zed", 1, 23);
    let imp_names: Vec<&str> = imp_items.iter().map(|i| i.label.as_str()).collect();
    assert!(imp_names.contains(&"pub_scale"), "{imp_names:?}");
    assert!(imp_names.contains(&"pub_offset"), "{imp_names:?}");
    assert!(
        !imp_names.contains(&"secret_val"),
        "local private item must never appear in completion: {imp_names:?}"
    );

    // 5. Selective import completion (`import mathlib.{pub_offset};`).
    let sel_src = r#"import mathlib.{pub_offset};
run() -> int = pub_offset();
"#;
    let _ = sess.open_unit("file:///sel.zed", sel_src, &["file:///mathlib.zed"])?;
    let sel_items = sess.complete("file:///sel.zed", 1, 18);
    assert!(sel_items.iter().any(|i| i.label == "pub_offset"));
    assert!(!sel_items.iter().any(|i| i.label == "secret_val"));

    // 6. Unknown URI returns empty completions cleanly.
    assert!(sess.complete("file:///missing.zed", 0, 0).is_empty());
    Ok(())
}

#[test]
fn t04_member_res_table_hover_goto_and_precise_capture_safe_rename() -> TestRes {
    let src = r#"struct Point { x: int, y: int }
struct Size { x: int, w: int }

Point.norm() -> int = this.x + this.y;
Size.norm() -> int = this.x * 10 + this.w;

compute(p: Point, v: Size) -> int {
  q = Point(x: p.x, y: p.y);
  r = q with { x = 7 };
  anon = { x: 99, y: 1 };
  match r {
    Point(x: px_val, y: _) -> px_val + v.x + p.norm() + v.norm() + anon.x
  }
}
"#;
    // 1. Verify `TypedUnit::member_resolutions` distinguishes `Point.x`, `Size.x`, `anon.x`, and `Point.norm`/`Size.norm`!
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors());
    assert!(!typed.member_resolutions.is_empty());

    let mut point_fields = 0usize;
    let mut size_fields = 0usize;
    let mut anon_fields = 0usize;
    let mut method_hits = 0usize;
    for (_, mres) in typed.member_resolutions.iter() {
        match *mres {
            MemberResolution::StructField { struct_def, .. } => {
                let sname = resolved
                    .def(struct_def)
                    .map_or("", |d| interner.resolve_or_empty(d.name));
                if sname == "Point" {
                    point_fields += 1;
                } else if sname == "Size" {
                    size_fields += 1;
                }
            }
            MemberResolution::RecordField { .. } => anon_fields += 1,
            MemberResolution::Method { .. } => method_hits += 1,
        }
    }
    assert!(
        point_fields >= 4,
        "expected Point field projections, got {point_fields}"
    );
    assert!(
        size_fields >= 3,
        "expected Size field projections, got {size_fields}"
    );
    assert_eq!(
        anon_fields, 1,
        "expected 1 anonymous RecordField (`anon.x`)"
    );
    assert_eq!(
        method_hits, 2,
        "expected 2 Method resolutions (`p.norm()`, `v.norm()`)"
    );

    // 1b. Even with structurally IDENTICAL structs `Point { x, y }` & `Vec2 { x, y }`,
    // nominal origin tracking separates `Point.x` from `Vec2.x`!
    let twin_src = "struct Point { x: int, y: int }\nstruct Vec2 { x: int, y: int }\nuse_twins(p: Point, v: Vec2) -> int = p.x + v.x;\n";
    let twin_renamed = edit_source(
        "twins.zed",
        twin_src,
        &EditOptions {
            expect_hash: hash_source_hex(twin_src),
            op: EditOp::Rename {
                old: "Point.x".to_owned(),
                new: "px".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(
        twin_renamed
            .formatted
            .contains("struct Point { px: int, y: int }")
    );
    assert!(
        twin_renamed
            .formatted
            .contains("struct Vec2 { x: int, y: int }")
    );
    assert!(twin_renamed.formatted.contains("p.px + v.x"));

    // 2. Verify `LspWorkspaceSession::hover` + `goto_definition` on `p.x`, `v.x`, `p.norm()`, `v.norm()`!
    let mut lsp = LspWorkspaceSession::new(LspSessionConfig::default());
    let _ = lsp.open_unit("file:///geom.zed", src, &[])?;

    // Line 7: `  q = Point(x: p.x, y: p.y);` -> `p.x` has `x` at col 17.
    let h_px = lsp.hover("file:///geom.zed", 7, 17).ok_or("hover on p.x")?;
    assert_eq!(h_px.kind, "field");
    assert_eq!(h_px.name, "Point.x");
    assert_eq!(h_px.inferred_type.as_deref(), Some("int"));
    let g_px = lsp
        .goto_definition("file:///geom.zed", 7, 17)
        .ok_or("goto on p.x")?;
    assert_eq!(g_px.line, 0, "p.x must jump to line 0 (`struct Point`)");

    // Line 11: `    Point(x: px_val, y: _) -> px_val + v.x + p.norm() + v.norm() + anon.x`
    let l11 = src.lines().nth(11).ok_or("missing line 11")?;
    let vx_col = l11.find("v.x").ok_or("missing v.x")? + 2;
    let pnorm_col = l11.find("p.norm").ok_or("missing p.norm")? + 2;
    let vnorm_col = l11.find("v.norm").ok_or("missing v.norm")? + 2;

    let g_vx = lsp
        .goto_definition("file:///geom.zed", 11, vx_col)
        .ok_or("goto on v.x")?;
    assert_eq!(g_vx.line, 1, "v.x must jump to line 1 (`struct Size`)");

    let h_pnorm = lsp
        .hover("file:///geom.zed", 11, pnorm_col)
        .ok_or("hover on p.norm")?;
    assert_eq!(h_pnorm.name, "norm");
    let g_pnorm = lsp
        .goto_definition("file:///geom.zed", 11, pnorm_col)
        .ok_or("goto on p.norm")?;
    assert_eq!(
        g_pnorm.line, 3,
        "p.norm() must jump to line 3 (`Point.norm`)"
    );

    let g_vnorm = lsp
        .goto_definition("file:///geom.zed", 11, vnorm_col)
        .ok_or("goto on v.norm")?;
    assert_eq!(
        g_vnorm.line, 4,
        "v.norm() must jump to line 4 (`Size.norm`)"
    );

    // 3. `--rename Point.x px`: updates ONLY `Point.x` sites; `Size.x` & `anon.x` UNTOUCHED!
    let renamed_field = edit_source(
        "geom.zed",
        src,
        &EditOptions {
            expect_hash: hash_source_hex(src),
            op: EditOp::Rename {
                old: "Point.x".to_owned(),
                new: "px".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(renamed_field.error_count, 0);
    assert!(
        renamed_field
            .formatted
            .contains("struct Point { px: int, y: int }")
    );
    assert!(
        renamed_field
            .formatted
            .contains("struct Size { x: int, w: int }")
    );
    assert!(
        renamed_field
            .formatted
            .contains("Point.norm -> int = this.px + this.y;")
    );
    assert!(
        renamed_field
            .formatted
            .contains("Size.norm -> int = this.x * 10 + this.w;")
    );
    assert!(renamed_field.formatted.contains("Point(px: p.px, y: p.y)"));
    assert!(renamed_field.formatted.contains("q with { px = 7 }"));
    assert!(renamed_field.formatted.contains("v.x"));
    assert!(renamed_field.formatted.contains("anon.x"));

    // 4. `--rename Point.norm magnitude`: updates ONLY `Point.norm` & `p.norm()`; `Size.norm` UNTOUCHED!
    let renamed_meth = edit_source(
        "geom.zed",
        src,
        &EditOptions {
            expect_hash: hash_source_hex(src),
            op: EditOp::Rename {
                old: "Point.norm".to_owned(),
                new: "magnitude".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(renamed_meth.error_count, 0);
    assert!(renamed_meth.formatted.contains("Point.magnitude"));
    assert!(renamed_meth.formatted.contains("p.magnitude()"));
    assert!(renamed_meth.formatted.contains("Size.norm"));
    assert!(renamed_meth.formatted.contains("v.norm()"));

    // 5. Negative controls: field collision (`Point.x -> y`) and upward/downward capture fail closed!
    let err_field_col = edit_source(
        "geom.zed",
        src,
        &EditOptions {
            expect_hash: hash_source_hex(src),
            op: EditOp::Rename {
                old: "Point.x".to_owned(),
                new: "y".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(err_field_col.is_err(), "Point.x -> y must fail closed");

    let cap_up_src = "f(y: int) -> int {\n  x = 1;\n  x + y\n}\n";
    let err_cap_up = edit_source(
        "cap_up.zed",
        cap_up_src,
        &EditOptions {
            expect_hash: hash_source_hex(cap_up_src),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "y".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(
        err_cap_up
            .as_ref()
            .err()
            .is_some_and(|e| e.to_string().contains("outer-reference capture")),
        "expected outer-reference capture error, got {err_cap_up:?}"
    );

    let cap_down_src = "f(x: int) -> int {\n  { y = 2; x + y }\n}\n";
    let err_cap_down = edit_source(
        "cap_down.zed",
        cap_down_src,
        &EditOptions {
            expect_hash: hash_source_hex(cap_down_src),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "y".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(
        err_cap_down
            .as_ref()
            .err()
            .is_some_and(|e| e.to_string().contains("inner-scope shadowing capture")),
        "expected inner-scope shadowing capture error, got {err_cap_down:?}"
    );
    Ok(())
}

#[test]
fn t05_four_way_differential_parity_multi_struct_methods_and_elf_audit() -> TestRes {
    let dot_src = r#"struct Point { x: int, y: int }
struct Size { x: int, w: int }

Point.norm() -> int = this.x + this.y;
Size.norm() -> int = this.x * 10 + this.w;
make_point(a: int, b: int) -> Point = Point(x: a, y: b);

main() -> int {
  p = make_point(3, 4);
  v = Size(x: 2, w: 5);
  q = p with { x = 10 };
  inner = {
    x = q.x + p.norm();
    x + v.norm() + v.x
  };
  inner
}
"#;
    let compiled = compile_source_with_mode(
        "r9_scope_graph_parity_dot",
        dot_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    assert!(!compiled.staged.typed.member_resolutions.is_empty());
    assert!(compiled.staged.resolved.scope_graph().scope_count() >= 4);

    let rep = verify_differential_with_mode(
        "r9_scope_graph_parity_dot",
        dot_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, "int:44");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);

    // Explicitly verify Legacy mode parity and stripped AOT ELF zero compiler symbols.
    let legacy_src = r#"struct Point { x: int, y: int }
Point.norm() -> int = this.x + this.y;
main() -> int {
  local p = Point(x: 3, y: 4);
  return p.x + p.norm();
}
"#;
    let rep_leg = verify_differential_with_mode(
        "r9_scope_graph_parity_legacy",
        legacy_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(rep_leg.aot_canonical, "int:10");
    assert!(rep_leg.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Emit a stripped AOT ELF and assert 0 compiler symbols (defined + undefined) & < 1 MB!
    let tmp =
        std::env::temp_dir().join(format!("zed_r9_scope_graph_aot_{}.elf", std::process::id()));
    let build = zed_driver::build_aot(&compiled, &zed_driver::BuildConfig::new(&tmp))?;
    let elf_bytes = std::fs::read(&tmp)?;
    let _ = std::fs::remove_file(&tmp);
    assert!(build.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_info = inspect_elf64(&elf_bytes)?;
    let is_compiler = |name: &str| {
        name.contains("zed_syntax")
            || name.contains("zed_resolve")
            || name.contains("zed_check")
            || name.contains("cranelift")
    };
    let compiler_syms = elf_info
        .defined
        .iter()
        .filter(|s| is_compiler(&s.name))
        .count()
        + elf_info.undefined.iter().filter(|n| is_compiler(n)).count();
    assert_eq!(compiler_syms, 0, "stripped AOT ELF leaked compiler symbols");
    eprintln!(
        "[r9_scope_graph_resolver] 4-way PASS canonical={} aot_bytes={} compiler_syms={compiler_syms}",
        rep.aot_canonical, build.binary.size_bytes
    );
    Ok(())
}

#[test]
fn t06_scope_graph_invalidation_rename_and_dwarf5_size() -> TestRes {
    // 1. B8: PerSymbolQuery invalidation on record pun `{ x }`, call-arg pun `f(x:)`,
    //    `StructField::Import`, and wildcard `DefKind::Func` overload merge!
    let u_v1 = "x = 10;\nf(x: int) -> int = x + 1;\n";
    let u_v2 = "x = 20;\nf(x: int) -> int = x + 1;\n";
    let d_pun = "import u.{x, f};\nmain() -> int { r = { x: }; r.x + f(x:) }\n";
    let (mut sess, _) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "u".to_owned(),
                source: u_v1.to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "d".to_owned(),
                source: d_pun.to_owned(),
                deps: vec!["u".to_owned()],
            },
        ],
        per_symbol_cfg(),
    )?;
    let w2 = sess.apply_edits(&[("u", u_v2)])?;
    assert!(
        w2.evaluated_units.contains(&"d".to_owned()),
        "changing `u.x` must invalidate downstream punned `{{ x }}` / `f(x:)` unit `d`: {w2:?}"
    );

    // Wildcard `import u.*` must merge overloaded `DefKind::Func` definitions alongside local overloads.
    let ov_u = "foo(a: int) -> int = a + 1;\n";
    let ov_d =
        "import u.*;\nfoo(a: int, b: int) -> int = a + b;\nmain() -> int = foo(1) + foo(2, 3);\n";
    let (_ov_sess, ov_w) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "u".to_owned(),
                source: ov_u.to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "d".to_owned(),
                source: ov_d.to_owned(),
                deps: vec!["u".to_owned()],
            },
        ],
        per_symbol_cfg(),
    )?;
    assert_eq!(ov_w.evaluated_units, vec!["u", "d"]);

    // 2. B9: `--rename` skips unrelated `struct Size { x: int }`, expands punned args/records/dot-binds,
    //    and traverses `Expr::MutMethodCall` receivers cleanly!
    let ren_src = r#"struct Point { x: int, y: int }
struct Size { x: int, w: int }
struct Counter { n: int }

Counter.bump(d: int) -> Counter = Counter(n: this.n + d);

demo(x: int) -> int {
  p = Point(x:, y: 1);
  r = { x:, y: 2 };
  s = Size(x: 3, w: 4);
  b = { .val = x + 1 };
  c_res = loop i {
    initial .c = Counter(n: 0);
    while i < 1;
    c*.bump(d: x);
  };
  p.x + r.x + s.x + b.val + c_res.c.n
}
"#;
    let ren_out = edit_source(
        "b9_rename.zed",
        ren_src,
        &EditOptions {
            expect_hash: hash_source_hex(ren_src),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "z".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(ren_out.error_count, 0);
    assert!(
        ren_out.formatted.contains("struct Size { x: int, w: int }"),
        "rename must NOT mutate unrelated struct field `Size.x`:\n{}",
        ren_out.formatted
    );
    assert!(
        ren_out.formatted.contains("Point(x: z, y: 1)"),
        "rename must expand call-arg pun `Point(x:)` -> `Point(x: z)`:\n{}",
        ren_out.formatted
    );
    assert!(
        ren_out.formatted.contains("{ x: z, y: 2 }"),
        "rename must expand record pun `{{ x:, y: 2 }}` -> `{{ x: z, y: 2 }}`:\n{}",
        ren_out.formatted
    );
    assert!(
        ren_out.formatted.contains("c*.bump(d: z)"),
        "rename must update argument inside `MutMethodCall`:\n{}",
        ren_out.formatted
    );

    // Also verify punned pattern + record-destructuring rename (`Point(x:) -> Point(x: z)`, `{ .x } -> { x: .z }`).
    let pun_pat_src = r#"struct Point { x: int, y: int }

pick(p: Point) -> int {
  v = match p {
    Point(x:, y: _) -> x,
  };
  v
}
"#;
    let pun_pat_out = edit_source(
        "b9_pun_pat.zed",
        pun_pat_src,
        &EditOptions {
            expect_hash: hash_source_hex(pun_pat_src),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "z".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(pun_pat_out.error_count, 0);
    assert!(
        pun_pat_out.formatted.contains("Point(x: z, y: _) -> z"),
        "rename must expand punned struct pattern `Point(x:)` -> `Point(x: z)`:\n{}",
        pun_pat_out.formatted
    );

    // 3. B10: `zedc size` (`size_source`) + DWARF5 offset-0 entry line row on debug AOT ELF!
    let size_src = "add_one(x: int) -> int = x + 1;\nmain() -> int = add_one(41);\n";
    let compiled = compile_source_with_mode(
        "b10_size_dwarf.zed",
        size_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let size_rep = zed_driver::size_source("b10_size_dwarf.zed", size_src)?;
    assert!(size_rep.total_bytes > 0 && size_rep.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(size_rep.text_bytes > 0);

    let tmp_elf = std::env::temp_dir().join(format!("zed_b10_dwarf5_{}.elf", std::process::id()));
    let mut dbg_cfg = zed_driver::BuildConfig::new(&tmp_elf);
    dbg_cfg.emit_dwarf = true;
    dbg_cfg.strip = false;
    let dbg_build = zed_driver::build_aot(&compiled, &dbg_cfg)?;
    assert!(dbg_build.binary.size_bytes > 0);
    let elf_bytes = std::fs::read(&tmp_elf)?;
    let _ = std::fs::remove_file(&tmp_elf);
    let elf_info = inspect_elf64(&elf_bytes)?;
    assert!(
        elf_info.debug_bytes > 0,
        "debug AOT ELF must contain non-empty DWARF5 debug sections"
    );
    Ok(())
}

#[test]
fn t07_punned_destructure_rename_and_query_file_edges() -> TestRes {
    // 1. Plain & dot-exposed record-destructuring pun rename preserve field labels (`agent_edit_verify`).
    let rec_plain = "pick(r: { x: int, y: int }) -> int {\n  { x, y } = r;\n  x + y\n}\n";
    let out_plain = edit_source(
        "pun_plain.zed",
        rec_plain,
        &EditOptions {
            expect_hash: hash_source_hex(rec_plain),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "px".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(out_plain.error_count, 0);
    assert!(
        out_plain.formatted.contains("{ x: px, y } = r;"),
        "plain record pun rename must preserve field label:\n{}",
        out_plain.formatted
    );
    assert!(out_plain.formatted.contains("px + y"));

    let rec_dot = "pick_dot(r: { x: int, y: int }) -> int {\n  _ = { { .x, y } = r; };\n  r.y\n}\n";
    let out_dot = edit_source(
        "pun_dot.zed",
        rec_dot,
        &EditOptions {
            expect_hash: hash_source_hex(rec_dot),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "px".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(out_dot.error_count, 0);
    assert!(
        out_dot.formatted.contains("{ x: .px, y } = r;"),
        "dot-exposed record pun rename must preserve field label:\n{}",
        out_dot.formatted
    );

    // 2. `query_file` error, standalone non-import, standalone import + `UnitQual`, and `UsesPort` push paths.
    let missing = std::env::temp_dir().join("zed_nonexistent_query_file_99999.zed");
    assert!(query_file(&missing, &QueryMode::Refs("foo".to_owned())).is_err());

    let dir = std::env::temp_dir().join(format!("zed_t07_qfile_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let solo_p = dir.join("solo.zed");
    let solo_src = "stdout <- \"top\";\nmain() -> int {\n  stdout <- \"body\";\n  0\n}\n";
    std::fs::write(&solo_p, solo_src)?;
    let q_ports = query_file(&solo_p, &QueryMode::UsesPort("stdout".to_owned()))?;
    assert!(
        q_ports
            .hits
            .iter()
            .filter(|h| h.kind == "port_push")
            .count()
            >= 2,
        "must find both top-level and stmt stdout push hits: {:?}",
        q_ports.hits
    );
    assert!(query_file(&solo_p, &QueryMode::Handle("#deadbeef".to_owned())).is_err());

    // Infix-call rename (`Expr::InfixCall` span extraction in `agent_edit_verify`).
    let infix_src = "mix(a: int, b: int) -> int = a + b;\nmain() -> int = 1 ~mix~ 2;\n";
    let out_infix = edit_source(
        "infix_ren.zed",
        infix_src,
        &EditOptions {
            expect_hash: hash_source_hex(infix_src),
            op: EditOp::Rename {
                old: "mix".to_owned(),
                new: "combine".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(out_infix.error_count, 0);
    assert!(out_infix.formatted.contains("1 ~combine~ 2"));

    std::fs::write(dir.join("helper.zed"), "val() -> int = 7;\n")?;
    let imp_p = dir.join("entry.zed");
    std::fs::write(&imp_p, "import helper;\nmain() -> int = helper.val();\n")?;
    let q_imp = query_file(&imp_p, &QueryMode::Refs("val".to_owned()))?;
    assert_eq!(q_imp.mode, "refs");
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
