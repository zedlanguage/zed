//! Unit tests covering fallback and truncated-span guard paths in [`super`].

use std::collections::BTreeMap;

use super::*;
use crate::unit_link_shims::OverloadShimRegistry;
use crate::unit_link_ufcs::resolve_mangled_target;
use zed_intern::Interner;
use zed_resolve::{DefId, UnitId};
use zed_span::Span;
use zed_syntax::ast::BindTarget;

#[expect(clippy::too_many_arguments, reason = "unit_link_tests compatibility")]
fn collect_expr_edits(
    s: &str,
    a: &AstArena,
    r: &UnitResolution,
    c: &LinkCtx<'_>,
    d: usize,
    sh: &mut OverloadShimRegistry,
    u: &mut std::collections::BTreeSet<String>,
    ed: &mut Vec<(usize, usize, String)>,
    fc: &mut Vec<crate::unit_link_ufcs::FieldUfcsCandidate>,
) {
    let mut ac = LinkAccum {
        shims: std::mem::take(sh),
        used_names: std::mem::take(u),
        field_cands: std::mem::take(fc),
        ..LinkAccum::default()
    };
    collect_expr_edits_cached(s, a, (r, c, &[]), d, &mut ac, ed);
    (*sh, *u, *fc) = (ac.shims, ac.used_names, ac.field_cands);
}

fn collect_decl_edits(
    unit: &LoadedUnit,
    raw_id: DeclId,
    is_entry: bool,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut rc = MethodRecvCache::default();
    collect_decl_edits_cached(unit, raw_id, is_entry, (unit_res, ctx), &mut rc, edits);
}
#[test]
fn covers_unit_link_fallback_helpers() {
    let empty = CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: None,
        diagnostics: DiagBag::new(),
    };
    assert!(
        empty.render_diagnostics(DiagFormat::Plain).is_empty() && empty.require_compiled().is_err()
    );

    let (interner, mut arena, s) = (Interner::new(), AstArena::new(), Span::synthetic());
    let e = arena.alloc_expr(Expr::Bool(true), s);
    let d_wild = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Wild],
            ty: None,
            value: e,
        },
        s,
    );
    let d_empty_bind = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: Vec::new(),
            ty: None,
            value: e,
        },
        s,
    );
    let d_expr = arena.alloc_decl(Decl::Expr(e), s);
    assert!(decl_header_parts(&arena, d_wild, &interner).is_none());
    assert!(decl_header_parts(&arena, d_empty_bind, &interner).is_none());
    assert!(decl_header_parts(&arena, d_expr, &interner).is_none());
    assert!(decl_header_parts(&arena, DeclId(999), &interner).is_none());

    let (mut g, p, empty_map) = (
        zed_resolve::UnitGraph::new(),
        zed_resolve::PreludeConfig::empty(),
        BTreeMap::new(),
    );
    let mut ws = zed_resolve::resolve_workspace(&mut g, &[], &interner, &p);
    let empty_set = ws.overloads.push(zed_resolve::OverloadSet {
        name: zed_intern::SymId(0),
        candidates: Vec::new().into(),
    });
    let single_set = ws.overloads.push(zed_resolve::OverloadSet {
        name: zed_intern::SymId(0),
        candidates: vec![DefId(0)].into(),
    });
    let pair_set = ws.overloads.push(zed_resolve::OverloadSet {
        name: zed_intern::SymId(0),
        candidates: vec![DefId(0), DefId(1)].into(),
    });
    assert!(resolve_mangled_target(&Resolution::Error, &ws, &empty_map).is_none());
    assert!(resolve_mangled_target(&Resolution::UnitQual(UnitId(0)), &ws, &empty_map).is_none());
    assert!(
        resolve_mangled_target(
            &Resolution::Ufcs {
                method_name: zed_intern::SymId(0),
                candidates: empty_set,
            },
            &ws,
            &empty_map,
        )
        .is_none()
    );
    assert!(
        resolve_mangled_target(
            &Resolution::Ufcs {
                method_name: zed_intern::SymId(0),
                candidates: single_set,
            },
            &ws,
            &empty_map,
        )
        .is_none()
    );
    let mut mixed_map = BTreeMap::new();
    mixed_map.insert(DefId(0), "__zed_u0_f".to_owned());
    mixed_map.insert(DefId(1), "__zed_u1_f".to_owned());
    assert!(
        resolve_mangled_target(
            &Resolution::Ufcs {
                method_name: zed_intern::SymId(0),
                candidates: pair_set,
            },
            &ws,
            &mixed_map,
        )
        .is_none()
    );
    assert_eq!(
        resolve_mangled_target(
            &Resolution::Ufcs {
                method_name: zed_intern::SymId(0),
                candidates: single_set,
            },
            &ws,
            &mixed_map,
        )
        .as_deref(),
        Some("__zed_u0_f")
    );
    // `link_workspace_to_source` fallback when `ws.resolved` is `None`.
    let unresolved = LoadedWorkspace {
        package_root: None,
        entry_unit: UnitId(0),
        manifest: None,
        manifest_file_id: None,
        manifest_source: None,
        dep_manifests: BTreeMap::new(),
        dep_roots: BTreeMap::new(),
        sources: zed_span::SourceMap::new(),
        interner: Interner::new(),
        graph: zed_resolve::UnitGraph::new(),
        units: Vec::new(),
        resolved: None,
        compile_order: Vec::new(),
        pin_mismatches: Vec::new(),
        syntax_mode: zed_syntax::SyntaxMode::Legacy,
        diagnostics: DiagBag::new(),
    };
    assert!(link_workspace_to_source(&unresolved).is_empty());
    assert!(
        resolve_mangled_target(
            &Resolution::Overload(zed_resolve::OverloadSetId(999)),
            &ws,
            &empty_map,
        )
        .is_none()
    );

    // Exercise unit-link non-match and truncated-source guards across expr, type, pat, and decl.
    let mut i2 = Interner::new();
    let src_u = "a = 1;\nf(x: int) -> int = x;\nmix(a: int, b: int) -> int = a + b;\ntype Box(T) = T;\nstruct P { x: int }\nP.get() -> int = this.x;\n";
    let src_m = "import u;\nimport u.{Box, P, f, mix};\nmain(v: Box(int)) -> int = match v { P(x: n) -> u.a + u.f(n) + n.f() + (n ~mix~ 1) };\n";
    let pu = zed_syntax::parse_module(zed_span::FileId(0), src_u, &mut i2);
    let pm = zed_syntax::parse_module(zed_span::FileId(1), src_m, &mut i2);
    let mut g2 = zed_resolve::UnitGraph::new();
    let uu = g2.add_unit(vec![i2.intern("u")]);
    let um = g2.add_unit(vec![i2.intern("m")]);
    for sp in zed_resolve::extract_imports_from_ast(&pm.arena, &pm.top_decls) {
        g2.add_import(um, sp);
    }
    let pr = zed_resolve::PreludeConfig::standard(&mut i2);
    let rw = zed_resolve::resolve_workspace(
        &mut g2,
        &[
            zed_resolve::WorkspaceUnitInput {
                unit: uu,
                arena: &pu.arena,
                top_decls: &pu.top_decls,
            },
            zed_resolve::WorkspaceUnitInput {
                unit: um,
                arena: &pm.arena,
                top_decls: &pm.top_decls,
            },
        ],
        &i2,
        &pr,
    );
    let (mangled_u, mut used_u) = build_mangle_table(um, &rw, &i2);
    let empty_unary = zed_hash::FastHashSet::default();
    let empty_ctx = LinkCtx {
        resolved: &rw,
        mangled: &empty_map,
        unary_mangled: &empty_unary,
        interner: &i2,
        graph: &g2,
    };
    let u_ctx = LinkCtx {
        resolved: &rw,
        mangled: &mangled_u,
        unary_mangled: &empty_unary,
        interner: &i2,
        graph: &g2,
    };
    let mut shims = OverloadShimRegistry::default();
    if let Some(ures) = rw.units.get(um) {
        let mut edits = Vec::new();
        let mut cands = Vec::new();
        collect_expr_edits(
            src_m,
            &pm.arena,
            ures,
            &empty_ctx,
            0,
            &mut shims,
            &mut used_u,
            &mut edits,
            &mut cands,
        );
        collect_expr_edits(
            "short",
            &pm.arena,
            ures,
            &u_ctx,
            0,
            &mut shims,
            &mut used_u,
            &mut edits,
            &mut cands,
        );
        collect_type_and_pat_edits("short", &pm.arena, ures, &u_ctx, &mut edits);
        assert!(edits.is_empty());
        let mut miss_edits = Vec::new();
        let blanks = " ".repeat(src_m.len());
        collect_expr_edits(
            &blanks,
            &pm.arena,
            ures,
            &u_ctx,
            0,
            &mut shims,
            &mut used_u,
            &mut miss_edits,
            &mut cands,
        );
        let dots = ".".repeat(src_m.len());
        collect_expr_edits(
            &dots,
            &pm.arena,
            ures,
            &u_ctx,
            0,
            &mut shims,
            &mut used_u,
            &mut miss_edits,
            &mut cands,
        );
        let mut ok_edits = Vec::new();
        collect_expr_edits(
            src_m,
            &pm.arena,
            ures,
            &u_ctx,
            0,
            &mut shims,
            &mut used_u,
            &mut ok_edits,
            &mut cands,
        );
        assert!(ok_edits.len() >= 4);
    }
    if let Some(ures_u) = rw.units.get(uu) {
        let mut edits = Vec::new();
        let fake_u = LoadedUnit {
            id: uu,
            path: vec!["u".to_owned()],
            dotted: "u".to_owned(),
            file_id: zed_span::FileId(0),
            disk_path: std::path::PathBuf::from("u.zed"),
            source: "short".to_owned(),
            parsed: pu,
            package_root: std::path::PathBuf::from("."),
            is_dependency: false,
            is_prelude: false,
            export_address: zed_hash::Digest::ZERO,
        };
        for &d in &fake_u.parsed.top_decls {
            collect_decl_edits(&fake_u, d, false, ures_u, &u_ctx, &mut edits);
        }
        assert!(edits.is_empty());
    }

    // Error propagation paths on `run_workspace_jit` / `build_workspace_aot` / `compile_workspace_file`.
    let missing = Path::new("/nonexistent_zed_unit_xyz.zed");
    assert!(compile_workspace_file(missing, PackageConfig::default()).is_err());
    assert!(
        run_workspace_jit(
            missing,
            PackageConfig::default(),
            &RunConfig::default(),
            None
        )
        .is_err()
    );
    assert!(
        build_workspace_aot(
            missing,
            PackageConfig::default(),
            &BuildConfig::new(std::env::temp_dir().join("zed_unused_out")),
        )
        .is_err()
    );

    // Compile-error `.zed` file exercises `compiled.require_compiled()?` in both JIT and AOT paths.
    let bad_file =
        std::env::temp_dir().join(format!("zed-unit-link-bad-{}.zed", std::process::id()));
    assert!(fs::write(&bad_file, "main() -> int = \"not_int\";\n").is_ok());
    assert!(
        run_workspace_jit(
            &bad_file,
            PackageConfig::default(),
            &RunConfig::default(),
            None
        )
        .is_err()
    );
    assert!(
        build_workspace_aot(
            &bad_file,
            PackageConfig::default(),
            &BuildConfig::new(std::env::temp_dir().join("zed_unused_out")),
        )
        .is_err()
    );
    let _ = fs::remove_file(&bad_file);

    // Overload candidate missing from `mangled` map returns `None`.
    let mut i3 = Interner::new();
    let p_ov = zed_syntax::parse_module(
        zed_span::FileId(0),
        "ov(x: int) -> int = x;\nov(x: int, y: int) -> int = x + y;\nmain() -> int = ov(1);\n",
        &mut i3,
    );
    let mut g3 = zed_resolve::UnitGraph::new();
    let u3 = g3.add_unit(vec![i3.intern("ov_u")]);
    let rw3 = zed_resolve::resolve_workspace(
        &mut g3,
        &[zed_resolve::WorkspaceUnitInput {
            unit: u3,
            arena: &p_ov.arena,
            top_decls: &p_ov.top_decls,
        }],
        &i3,
        &zed_resolve::PreludeConfig::empty(),
    );
    if let Some(ures3) = rw3.units.get(u3) {
        for raw in 0..u32::try_from(p_ov.arena.expr_count()).unwrap_or(u32::MAX) {
            if let Some(res @ Resolution::Overload(_)) = ures3.expr_resolution(ExprId(raw)) {
                assert!(resolve_mangled_target(res, &rw3, &empty_map).is_none());
            }
        }
    }

    // Salted overload mangling in `build_mangle_table` must never collide with `s1_<name>`.
    let mut i4 = Interner::new();
    let p_entry = zed_syntax::parse_module(
        zed_span::FileId(0),
        "__zed_u1_pub_f = 99;\nmain() -> int = __zed_u1_pub_f;\n",
        &mut i4,
    );
    let p_dep = zed_syntax::parse_module(
        zed_span::FileId(1),
        "s1_f = 10;\nf(x: int) -> int = x;\nf(x: bool) -> int = 0;\n",
        &mut i4,
    );
    let mut g4 = zed_resolve::UnitGraph::new();
    let u0 = g4.add_unit(vec![i4.intern("main")]);
    let u1 = g4.add_unit(vec![i4.intern("dep")]);
    let rw4 = zed_resolve::resolve_workspace(
        &mut g4,
        &[
            zed_resolve::WorkspaceUnitInput {
                unit: u0,
                arena: &p_entry.arena,
                top_decls: &p_entry.top_decls,
            },
            zed_resolve::WorkspaceUnitInput {
                unit: u1,
                arena: &p_dep.arena,
                top_decls: &p_dep.top_decls,
            },
        ],
        &i4,
        &zed_resolve::PreludeConfig::empty(),
    );
    let (mtable, _) = crate::unit_link_ufcs::build_mangle_table(u0, &rw4, &i4);
    let dep_res = rw4.units.get(u1).expect("u1 res");
    let d_s1 = dep_res.decl_def(p_dep.top_decls[0]).expect("s1_f");
    let d_f1 = dep_res.decl_def(p_dep.top_decls[1]).expect("f1");
    let d_f2 = dep_res.decl_def(p_dep.top_decls[2]).expect("f2");
    assert_eq!(
        mtable.get(&d_f1),
        mtable.get(&d_f2),
        "overloads must share mangled name"
    );
    assert_ne!(
        mtable.get(&d_f1),
        mtable.get(&d_s1),
        "salted f must not collide with s1_f"
    );
}

#[test]
fn build_mangle_table_scales_on_heavily_overloaded_units() {
    use std::fmt::Write as _;

    let build_ws = |n: usize| {
        let mut interner = Interner::new();
        let mut dep_src = String::with_capacity(n * 48);
        for i in 0..n {
            let _ = writeln!(dep_src, "struct T{i} {{ v: int }}");
            let _ = writeln!(dep_src, "f(x: T{i}) -> int = x.v;");
        }
        let p_entry =
            zed_syntax::parse_module(zed_span::FileId(0), "main() -> int = 0;\n", &mut interner);
        let p_dep = zed_syntax::parse_module(zed_span::FileId(1), &dep_src, &mut interner);
        let mut g = zed_resolve::UnitGraph::new();
        let u0 = g.add_unit(vec![interner.intern("main")]);
        let u1 = g.add_unit(vec![interner.intern("dep")]);
        let rw = zed_resolve::resolve_workspace(
            &mut g,
            &[
                zed_resolve::WorkspaceUnitInput {
                    unit: u0,
                    arena: &p_entry.arena,
                    top_decls: &p_entry.top_decls,
                },
                zed_resolve::WorkspaceUnitInput {
                    unit: u1,
                    arena: &p_dep.arena,
                    top_decls: &p_dep.top_decls,
                },
            ],
            &interner,
            &zed_resolve::PreludeConfig::empty(),
        );
        (interner, u0, u1, p_dep, rw)
    };
    let (interner, u0, u1, p_dep, rw) = build_ws(512);
    let (mtable, _) = crate::unit_link_ufcs::build_mangle_table(u0, &rw, &interner);
    let dep_res = rw.units.get(u1).expect("dep res");
    let first_f = dep_res.decl_def(p_dep.top_decls[1]).expect("first f");
    let last_f = dep_res.decl_def(p_dep.top_decls[1023]).expect("last f");
    assert_eq!(mtable.get(&first_f), mtable.get(&last_f));
    assert_eq!(mtable.len(), 1024);
}

#[test]
fn resolve_field_ufcs_rewrites_respects_legacy_and_dot_assign_modes() {
    let base =
        std::env::temp_dir().join(format!("zed-unit-link-ufcs-modes-{}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(base.join("ds")).expect("create ds dir");
    fs::write(base.join("zed.manifest"), "version = \"0.1.0\";\n").expect("write manifest");

    // Legacy mode: `local` inside block + imported unary `node_id` colliding with struct field `en.node_id`.
    fs::write(
        base.join("ds/id.zed"),
        "node_id(x: int) -> int = x + 100;\n",
    )
    .expect("write legacy ds/id.zed");
    let legacy_entry = base.join("main_legacy.zed");
    fs::write(
        &legacy_entry,
        "import ds.id.{node_id};\n\
         struct Entry { node_id: int }\n\
         read_both(en: Entry, raw: int) -> int {\n\
             local a = en.node_id;\n\
             local b = raw.node_id;\n\
             a + b\n\
         }\n\
         main() -> int = read_both(Entry(node_id: 7), 5);\n",
    )
    .expect("write main_legacy.zed");
    let leg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::Legacy,
        ..Default::default()
    };
    let leg_out = run_workspace_jit(&legacy_entry, leg_cfg, &RunConfig::default(), None)
        .expect("legacy workspace must link and execute cleanly");
    assert_eq!(leg_out.surface, "112");

    // DotAssign mode: bare local bindings + dot-exposed block record `.sum` +
    // imported unary `node_id` colliding with struct field `en.node_id`.
    fs::write(
        base.join("ds/id.zed"),
        "node_id(x: int) -> int {\n\
             shifted = x + 100;\n\
             shifted\n\
         }\n",
    )
    .expect("write dot-assign ds/id.zed");
    let dot_entry = base.join("main_dot.zed");
    fs::write(
        &dot_entry,
        "import ds.id.{node_id};\n\
         struct Entry { node_id: int }\n\
         read_both(en: Entry, raw: int) -> int {\n\
             pair = { .field_v = en.node_id; .ufcs_v = raw.node_id; };\n\
             total = pair.field_v + pair.ufcs_v;\n\
             total\n\
         }\n\
         main() -> int = read_both(Entry(node_id: 7), 5);\n",
    )
    .expect("write main_dot.zed");
    let dot_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    };
    let dot_out = run_workspace_jit(&dot_entry, dot_cfg, &RunConfig::default(), None)
        .expect("dot-assign workspace must disambiguate en.node_id vs raw.node_id cleanly");
    assert_eq!(dot_out.surface, "112");

    // Also exercise direct `link_workspace_to_source(&ws)` preserving DotAssign mode!
    let ws = crate::load_workspace_from_file(&dot_entry, &dot_cfg).expect("load dot ws");
    let linked = link_workspace_to_source(&ws);
    assert!(
        linked.contains("en.node_id"),
        "field read must stay en.node_id:\n{linked}"
    );
    assert!(
        linked.contains("raw.__zed_u"),
        "unary UFCS call must rewrite to mangled helper:\n{linked}"
    );
    let _ = fs::remove_dir_all(&base);
}
