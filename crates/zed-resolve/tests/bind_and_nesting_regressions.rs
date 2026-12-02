#![forbid(unsafe_code)]
//! Regression tests for `O(1)` wide multi-target binding registration and
//! `O(1)` dense active-declaration tracking across deeply nested local functions.

use std::fmt::Write as _;

use zed_intern::StringInterner;
use zed_resolve::{
    GrantPolicy, PreludeConfig, ResolveError, UnitGrantInput, UnitGraph, WorkspaceUnitInput,
    check_package_grants, parse_manifest, resolve_unit, resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn wide_multi_target_bind_preserves_order_all_defs_and_grants() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);

    let count = 64usize;
    let mut dep_src = String::new();
    for i in 0..count {
        if i > 0 {
            dep_src.push_str(", ");
        }
        let _ = write!(dep_src, "k{i:03}");
    }
    dep_src.push_str(" = print(\"cap\");\n");

    let dep_p = parse_module(FileId(0), &dep_src, &mut interner);
    assert!(dep_p.errors.is_empty(), "{:?}", dep_p.errors);
    let main_src = "import dep;\nmain() -> int = dep.k000 + dep.k031 + dep.k063;\n";
    let main_p = parse_module(FileId(1), main_src, &mut interner);
    assert!(main_p.errors.is_empty(), "{:?}", main_p.errors);

    let mut graph = UnitGraph::new();
    let dep_sym = interner.intern("dep");
    let main_sym = interner.intern("app");
    let dep_u = graph.add_unit(vec![dep_sym]);
    let main_u = graph.add_unit(vec![main_sym]);

    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: dep_u,
                arena: &dep_p.arena,
                top_decls: &dep_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: main_u,
                arena: &main_p.arena,
                top_decls: &main_p.top_decls,
            },
        ],
        &interner,
        &prelude,
    );
    assert!(!ws.has_errors(), "{:?}", ws.errors);

    let dep_res = ws.units.get(dep_u);
    assert!(dep_res.is_some());
    if let Some(unit_res) = dep_res {
        let all_defs = unit_res.decl_all_defs(dep_p.top_decls[0]);
        assert_eq!(all_defs.len(), count);
        for (i, &def_id) in all_defs.iter().enumerate() {
            let expected = format!("k{i:03}");
            let actual = ws
                .defs
                .get(def_id)
                .and_then(|info| interner.resolve(info.name));
            assert_eq!(actual, Some(expected.as_str()));
        }
        assert_eq!(
            unit_res.decl_def(dep_p.top_decls[0]),
            all_defs.last().copied()
        );
    }

    // Grant checking must see the clock capability through `decl_all_defs` on `dep.k063`.
    let empty_m = parse_manifest(FileId(2), "version = \"0.1.0\";\n").unwrap_or_default();
    let dep_path = vec!["dep".to_owned()];
    let main_path = vec!["app".to_owned()];
    let violations = check_package_grants(
        main_u,
        Some(&empty_m),
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &[
            UnitGrantInput {
                unit: dep_u,
                path: &dep_path,
                arena: &dep_p.arena,
                top_decls: &dep_p.top_decls,
                package_id: 1,
                own_manifest: Some(&empty_m),
                is_dependency: true,
                is_prelude: false,
            },
            UnitGrantInput {
                unit: main_u,
                path: &main_path,
                arena: &main_p.arena,
                top_decls: &main_p.top_decls,
                package_id: 0,
                own_manifest: None,
                is_dependency: false,
                is_prelude: false,
            },
        ],
        &interner,
    );
    assert!(
        !violations.is_empty(),
        "ungranted clock capability through wide multi-target bind must be reported"
    );
}

#[test]
fn nested_active_decl_preserves_self_recursion_and_overload_pending_active() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);

    // 1. Self-recursive local function never read outside its own body MUST trigger UnusedBinding.
    let src_unused = "\
main(x: int) -> int {
  local rec(n: int) -> int = if n <= 0 { 0 } else { rec(n - 1) };
  x + 1
}
";
    let p_unused = parse_module(FileId(0), src_unused, &mut interner);
    assert!(p_unused.errors.is_empty(), "{:?}", p_unused.errors);
    let r_unused = resolve_unit(&p_unused.arena, &p_unused.top_decls, &interner, &prelude);
    assert!(
        r_unused.errors.iter().any(|e| matches!(
            e,
            ResolveError::UnusedBinding { name, .. } if interner.resolve(*name) == Some("rec")
        )),
        "self-only recursive local fn must still report UnusedBinding: {:?}",
        r_unused.errors
    );

    // 2. Self-recursive local overload set: when ov#2 calls `ov(x)`, ov#1 (inactive) is marked
    //    read via `pending_active`, while ov#2 (still active) remains unread until called outside.
    let src_ov_unused = "\
struct A { v: int }
struct B { v: int }
main(a: A) -> int {
  local ov(x: A) -> int = ov(x);
  local ov(x: B) -> int = ov(x);
  a.v
}
";
    let p_ov_u = parse_module(FileId(1), src_ov_unused, &mut interner);
    assert!(p_ov_u.errors.is_empty(), "{:?}", p_ov_u.errors);
    let r_ov_u = resolve_unit(&p_ov_u.arena, &p_ov_u.top_decls, &interner, &prelude);
    let unused_ov = r_ov_u
        .errors
        .iter()
        .filter(|e| matches!(e, ResolveError::UnusedBinding { name, .. } if interner.resolve(*name) == Some("ov")))
        .count();
    assert_eq!(
        unused_ov, 1,
        "second self-only local overload must remain unread via pending_active: {:?}",
        r_ov_u.errors
    );

    let src_ov_used = "\
struct A { v: int }
struct B { v: int }
main(a: A) -> int {
  local ov(x: A) -> int = ov(x);
  local ov(x: B) -> int = ov(x);
  ov(a)
}
";
    let p_ov_ok = parse_module(FileId(2), src_ov_used, &mut interner);
    assert!(p_ov_ok.errors.is_empty(), "{:?}", p_ov_ok.errors);
    let r_ov_ok = resolve_unit(&p_ov_ok.arena, &p_ov_ok.top_decls, &interner, &prelude);
    assert!(!r_ov_ok.has_errors(), "{:?}", r_ov_ok.errors);

    // 3. Deeply nested local functions where outer bindings are read and inner calls chain cleanly.
    let mut deep = String::from("main(seed: int) -> int {\n");
    let depth = 32usize;
    for i in 0..depth {
        let _ = writeln!(deep, "  local f{i:02}(v{i:02}: int) -> int {{");
    }
    let last = depth - 1;
    let _ = writeln!(deep, "  seed + v{last:02}");
    for i in (0..depth).rev() {
        let arg = if i == 0 {
            "seed".to_owned()
        } else {
            format!("v{:02}", i - 1)
        };
        let _ = writeln!(deep, "  }}\n  f{i:02}({arg})");
    }
    deep.push_str("}\n");
    let p_deep = parse_module(FileId(3), &deep, &mut interner);
    assert!(p_deep.errors.is_empty(), "{:?}", p_deep.errors);
    let r_deep = resolve_unit(&p_deep.arena, &p_deep.top_decls, &interner, &prelude);
    assert!(!r_deep.has_errors(), "{:?}", r_deep.errors);
}
