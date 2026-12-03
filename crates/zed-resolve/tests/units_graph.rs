//! Multi-unit import graph, visibility/privacy, capability grants, selective
//! aliased imports, ambiguity detection, and `zed-ds` cycle/SCC tests.

use std::collections::BTreeMap;

use zed_intern::StringInterner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::Expr;
use zed_syntax::parse_module;

use zed_resolve::{
    DefId, ImportItem, ImportSpec, ImportTarget, PreludeConfig, PublicLookup, Resolution,
    ResolveError, UnitGraph, WorkspaceUnitInput, extract_imports_from_ast, resolve_unit_with_graph,
    resolve_workspace, verify_acyclic_imports,
};

#[test]
fn multi_unit_workspace_resolves_qualified_selective_aliased_ufcs_and_overloads() {
    let mut interner = StringInterner::new();
    let math_src = r#"
PI = 3;
local secret_seed = 99;
local struct SecretBox { v: int }
use_secret(b: SecretBox) -> int = b.v + secret_seed;
struct Vec2 {
    x: int,
    y: int,
}
Vec2.norm() -> int = this.x + this.y;
add(a: int, b: int) -> int = a + b;
abs(v: Vec2) -> int = v.x + v.y;
"#;
    let app_src = r#"
import math as m;
import math.{add, Vec2, abs};

abs(x: bool) -> int = 1;

run(p: m.Vec2, q: Vec2) -> int {
    s1 = m.add(p.x, m.PI);
    s2 = add(q.y, p.norm());
    s3 = abs(p);
    s4 = match p {
        m.Vec2(x: vx, y: vy) -> vx + vy,
    };
    return s1 + s2 + s3 + s4;
}
"#;
    let math_parsed = parse_module(FileId(0), math_src, &mut interner);
    let app_parsed = parse_module(FileId(1), app_src, &mut interner);
    assert!(math_parsed.errors.is_empty());
    assert!(app_parsed.errors.is_empty());

    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let math_id = graph.add_unit(vec![interner.intern("math")]);
    let app_id = graph.add_unit(vec![interner.intern("app")]);
    // Idempotent add_unit returns existing handle.
    assert_eq!(graph.add_unit(vec![interner.intern("math")]), math_id);

    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: app_id,
                arena: &app_parsed.arena,
                top_decls: &app_parsed.top_decls,
            },
            WorkspaceUnitInput {
                unit: math_id,
                arena: &math_parsed.arena,
                top_decls: &math_parsed.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    assert!(!ws.has_errors(), "errors: {:?}", ws.errors);
    assert_eq!(ws.compile_order, vec![math_id, app_id]);

    // Private `local` definitions NEVER leak into public exports or doc lookups.
    let math_exports = &ws.units.get(math_id).unwrap().exports;
    let secret_val = interner.get("secret_seed").unwrap();
    let secret_ty = interner.get("SecretBox").unwrap();
    assert_eq!(
        math_exports.lookup_public_value(secret_val),
        PublicLookup::Private
    );
    assert_eq!(
        math_exports.lookup_public_type(secret_ty),
        PublicLookup::Private
    );
    assert_eq!(math_exports.lookup_public_doc(secret_val), None);
    assert_eq!(math_exports.lookup_public_doc(secret_ty), None);

    // Public items are visible in doc lookups.
    let add_sym = interner.get("add").unwrap();
    assert!(math_exports.lookup_public_doc(add_sym).is_some());

    // `abs` in `app` merged 3 overloads: prelude `abs` + imported `math.abs` + local `app.abs`!
    let app_res = ws.units.get(app_id).unwrap();
    let abs_sym = interner.get("abs").unwrap();
    let has_three_way_abs = ws
        .overloads
        .values()
        .any(|set| set.name == abs_sym && set.candidates.len() == 3);
    assert!(has_three_way_abs);
    assert!(app_res.decl_def(app_parsed.top_decls[2]).is_some());
}

#[test]
fn enforces_private_items_aliased_selective_imports_ambiguity_and_typo_hints() {
    let mut interner = StringInterner::new();
    let lib_src = r#"
pub_val = 42;
local hidden_val = 7;
local type HiddenTy = int;
type PubTy = int;
"#;
    let use_src = r#"
run(a: RenamedTy, b: lib.HiddenTy, c: lib.PubTyp) -> int {
    x = renamed_val;
    y = lib.hidden_val;
    z = lib.pub_va;
    return x + y + z;
}
"#;
    let lib_parsed = parse_module(FileId(0), lib_src, &mut interner);
    let use_parsed = parse_module(FileId(1), use_src, &mut interner);
    assert!(lib_parsed.errors.is_empty());
    assert!(use_parsed.errors.is_empty());

    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let lib_sym = interner.intern("lib");
    let lib_id = graph.add_unit(vec![lib_sym]);
    let use_id = graph.add_unit(vec![interner.intern("consumer")]);

    let span = Span::new(FileId(1), BytePos(0), BytePos(10));
    // Whole-unit import + selective aliased import (`import lib { pub_val as renamed_val, PubTy as RenamedTy }`).
    graph.add_import(
        use_id,
        ImportSpec {
            path: vec![lib_sym],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span,
        },
    );
    graph.add_import(
        use_id,
        ImportSpec {
            path: vec![lib_sym],
            target: ImportTarget::Selective(vec![
                ImportItem {
                    original: interner.intern("pub_val"),
                    local_name: interner.intern("renamed_val"),
                    span,
                },
                ImportItem {
                    original: interner.intern("PubTy"),
                    local_name: interner.intern("RenamedTy"),
                    span,
                },
                ImportItem {
                    original: interner.intern("hidden_val"),
                    local_name: interner.intern("try_steal"),
                    span,
                },
                ImportItem {
                    original: interner.intern("pub_va"),
                    local_name: interner.intern("bad_import"),
                    span,
                },
            ]),
            pin: None,
            span,
        },
    );

    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: lib_id,
                arena: &lib_parsed.arena,
                top_decls: &lib_parsed.top_decls,
            },
            WorkspaceUnitInput {
                unit: use_id,
                arena: &use_parsed.arena,
                top_decls: &use_parsed.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    let priv_count = ws
        .errors
        .iter()
        .filter(|e| matches!(e, ResolveError::PrivateItem { .. }))
        .count();
    assert_eq!(priv_count, 3); // selective hidden_val + lib.hidden_val + lib.HiddenTy

    let pub_val_sym = interner.get("pub_val").unwrap();
    let pub_ty_sym = interner.get("PubTy").unwrap();
    let hidden_sym = interner.get("hidden_val").unwrap();
    assert!(ws.errors.iter().any(|e| matches!(
        e,
        ResolveError::UnknownImportItem { suggestions, .. }
            if suggestions.iter().any(|s| s.name == pub_val_sym)
                && suggestions.iter().all(|s| s.name != hidden_sym)
    )));
    assert!(ws.errors.iter().any(|e| matches!(
        e,
        ResolveError::UnknownImportItem { suggestions, .. }
            if suggestions.iter().any(|s| s.name == pub_ty_sym)
    )));
}

#[test]
fn detects_unit_vs_selective_import_ambiguity_in_both_orders() {
    for order_unit_first in [true, false] {
        let mut interner = StringInterner::new();
        let foo_src = "foo = 1;\n";
        let main_src = if order_unit_first {
            "import a.foo;\nimport a.foo.{foo};\nx = foo;\n"
        } else {
            "import a.foo.{foo};\nimport a.foo;\nx = foo;\n"
        };
        let foo_parsed = parse_module(FileId(0), foo_src, &mut interner);
        let main_parsed = parse_module(FileId(1), main_src, &mut interner);
        assert!(foo_parsed.errors.is_empty());
        assert!(main_parsed.errors.is_empty());

        let prelude = PreludeConfig::standard(&mut interner);
        let mut graph = UnitGraph::new();
        let foo_id = graph.add_unit(vec![interner.intern("a"), interner.intern("foo")]);
        let main_id = graph.add_unit(vec![interner.intern("main")]);

        let ws = resolve_workspace(
            &mut graph,
            &[
                WorkspaceUnitInput {
                    unit: foo_id,
                    arena: &foo_parsed.arena,
                    top_decls: &foo_parsed.top_decls,
                },
                WorkspaceUnitInput {
                    unit: main_id,
                    arena: &main_parsed.arena,
                    top_decls: &main_parsed.top_decls,
                },
            ],
            &interner,
            &prelude,
        );
        assert!(
            ws.errors
                .iter()
                .any(|e| matches!(e, ResolveError::AmbiguousName { .. })),
            "expected AmbiguousName for order_unit_first={order_unit_first}, got {:?}",
            ws.errors
        );
    }
}

#[test]
fn detects_cycles_with_elementary_witness_sccs_capabilities_and_pins() {
    let mut interner = StringInterner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let net_cap = interner.intern("net");

    let mut graph = UnitGraph::new();
    assert!(graph.is_empty());
    let ua = graph.add_unit(vec![a]);
    let ub = graph.add_unit(vec![b]);
    let uc = graph.add_unit(vec![c]);
    assert_eq!(graph.len(), 3);

    let span = Span::new(FileId(0), BytePos(0), BytePos(5));
    let mk = |sym| ImportSpec {
        path: vec![sym],
        target: ImportTarget::Unit { alias: None },
        pin: None,
        span,
    };

    // Acyclic chain a -> b -> c with capability check.
    graph.add_import(ua, mk(b));
    graph.add_import(ub, mk(c));
    graph.require_capability(uc, net_cap);
    let cap_errs = graph.topo_order().unwrap_err();
    assert!(cap_errs.iter().any(|e| matches!(
        e,
        ResolveError::MissingCapability { capability, unit, .. }
            if *capability == net_cap && *unit == ub
    )));

    graph.grant_capability(ub, net_cap);
    assert_eq!(graph.topo_order().unwrap(), vec![uc, ub, ua]);
    let sccs = graph.strongly_connected();
    assert_eq!(sccs.components.len(), 3);

    // Close cycle c -> a and verify elementary cycle witness [a, b, c, a] (up to rotation).
    graph.add_import(uc, mk(a));
    let cycle_errs = graph.topo_order().unwrap_err();
    let cycle_err = cycle_errs
        .iter()
        .find(|e| matches!(e, ResolveError::UnitImportCycle { .. }))
        .unwrap();
    if let ResolveError::UnitImportCycle { cycle, names } = cycle_err {
        assert_eq!(cycle.len(), 4);
        assert_eq!(cycle.first(), cycle.last());
        assert_eq!(names.len(), 4);
    }

    // Legacy `verify_acyclic_imports` API backed by `zed-ds`.
    let dag = BTreeMap::from([(a, vec![b, c]), (b, vec![c]), (c, vec![])]);
    assert_eq!(verify_acyclic_imports(&dag), Ok(()));
    let cyclic = BTreeMap::from([(a, vec![b]), (b, vec![c]), (c, vec![a])]);
    assert!(matches!(
        verify_acyclic_imports(&cyclic),
        Err(ResolveError::ImportCycle(_))
    ));

    // Annotated pinned import extraction.
    let pinned_src = "@checked import a.b @hash(\"deadbeef\");\n";
    let parsed = parse_module(FileId(0), pinned_src, &mut interner);
    assert!(parsed.errors.is_empty());
    let specs = extract_imports_from_ast(&parsed.arena, &parsed.top_decls);
    assert_eq!(specs.len(), 1);
    assert!(specs[0].pin.is_some());

    // Workspace returns cycle errors cleanly without panicking.
    let prelude = PreludeConfig::empty();
    let ws = resolve_workspace(&mut graph, &[], &interner, &prelude);
    assert!(ws.has_errors());
    assert!(ws.compile_order.is_empty());
    let _ = Resolution::Error;
}

#[test]
fn selective_import_uses_target_export_metadata_not_local_def_ids() {
    let mut interner = StringInterner::new();
    let dep_sym = interner.intern("dep");
    let app_sym = interner.intern("app");
    let add_sym = interner.intern("add");
    let abs_sym = interner.intern("abs");
    let norm_sym = interner.intern("norm");
    let val_k_sym = interner.intern("val_k");

    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let dep_id = graph.add_unit(vec![dep_sym]);
    let app_id = graph.add_unit(vec![app_sym]);

    // Populate dep exports with low DefIds (0..4) that numerically overlap with
    // the importing unit's prelude DefIds, exercising standalone export metadata.
    let dep_exports = &mut graph.unit_mut(dep_id).unwrap().exports;
    dep_exports.add_public_func(add_sym, DefId(0));
    dep_exports.add_public_func(add_sym, DefId(1));
    dep_exports.add_public_func(abs_sym, DefId(2));
    dep_exports.add_public_method(norm_sym, DefId(3));
    dep_exports.add_public_value(val_k_sym, DefId(4));

    let app_src = r#"
import dep.{add, abs, norm, val_k};

run(v: int) -> int {
    a = add(1, 2);
    b = abs(v);
    c = v.norm();
    return a + b + c + val_k;
}
"#;
    let parsed = parse_module(FileId(0), app_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let resolved = resolve_unit_with_graph(
        app_id,
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &prelude,
        &graph,
    );
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);

    let mut saw_add_overload = false;
    let mut saw_abs_overload = false;
    let mut saw_norm_ufcs = false;
    for (expr_id, res) in resolved.expr_resolutions() {
        match (parsed.arena.expr(expr_id), res) {
            (Some(Expr::Call { .. }), Resolution::Overload(set_id)) => {
                let set = resolved.overload_set(*set_id).unwrap();
                if set.name == add_sym {
                    assert_eq!(set.candidates, vec![DefId(0), DefId(1)]);
                    saw_add_overload = true;
                } else if set.name == abs_sym {
                    assert_eq!(set.candidates.len(), 2);
                    assert!(set.candidates.contains(&DefId(2)));
                    saw_abs_overload = true;
                }
            }
            (
                Some(Expr::MethodCall { method, .. }),
                Resolution::Ufcs {
                    method_name,
                    candidates,
                },
            ) if *method == norm_sym && *method_name == norm_sym => {
                assert!(
                    resolved
                        .overload_candidates(*candidates)
                        .contains(&DefId(3))
                );
                saw_norm_ufcs = true;
            }
            _ => {}
        }
    }
    assert!(saw_add_overload);
    assert!(saw_abs_overload);
    assert!(saw_norm_ufcs);

    // Normative 4-tier resolution (A3-16): Tier-2 unit top-level `val_k = 99`
    // cleanly shadows Tier-3 selective import `import dep.{val_k}` without error.
    let shadow_src = "import dep.{val_k};\nval_k = 99;\nread_k() -> int = val_k;\n";
    let shadow_parsed = parse_module(FileId(1), shadow_src, &mut interner);
    let shadow_res = resolve_unit_with_graph(
        app_id,
        &shadow_parsed.arena,
        &shadow_parsed.top_decls,
        &interner,
        &prelude,
        &graph,
    );
    assert!(
        shadow_res.errors.is_empty(),
        "Tier-2 unit val_k must shadow Tier-3 selective import, got {:?}",
        shadow_res.errors
    );
    let unit_val_k = shadow_res.decl_def(shadow_parsed.top_decls[1]);
    assert!(unit_val_k.is_some());
    assert!(shadow_res.expr_resolutions().any(|(_, r)| matches!(
        r,
        Resolution::Single(d) if Some(*d) == unit_val_k
    )));

    // Same-tier duplicate non-overloadable value still emits DuplicateDef.
    let dup_src = "val_k = 1;\nval_k = 2;\n";
    let dup_parsed = parse_module(FileId(2), dup_src, &mut interner);
    let dup_res = resolve_unit_with_graph(
        app_id,
        &dup_parsed.arena,
        &dup_parsed.top_decls,
        &interner,
        &prelude,
        &graph,
    );
    assert!(
        dup_res
            .errors
            .iter()
            .any(|e| matches!(e, ResolveError::DuplicateDef { name, .. } if *name == val_k_sym)),
        "expected DuplicateDef for same-tier val_k, got {:?}",
        dup_res.errors
    );
}
