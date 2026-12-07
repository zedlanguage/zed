//! Regression tests for package-deduplicated grant bucketing (Option A) and
//! multi-package per-denier fallback (Option B) across both declaration and
//! unit-level fallback capabilities.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_intern::StringInterner;
use zed_resolve::{
    GrantPolicy, PreludeConfig, UnitGrantInput, UnitGraph, WorkspaceUnitInput,
    check_package_grants, parse_manifest, resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn single_pkg_grant_inputs<'a>(
    units: &'a [(zed_resolve::UnitId, Vec<String>, zed_syntax::ParseOutput)],
    caller_m: &'a zed_resolve::PackageManifest,
) -> Vec<UnitGrantInput<'a>> {
    units
        .iter()
        .enumerate()
        .map(|(idx, (u, path, p))| {
            let is_root = idx + 1 == units.len();
            let is_caller = idx + 2 == units.len();
            UnitGrantInput {
                unit: *u,
                path,
                arena: &p.arena,
                top_decls: &p.top_decls,
                package_id: if is_root {
                    0
                } else if is_caller {
                    1
                } else {
                    2
                },
                own_manifest: is_caller.then_some(caller_m),
                is_dependency: !is_root,
                is_prelude: false,
            }
        })
        .collect()
}

fn run_single_pkg_lines_case(
    omit_idx: Option<usize>,
) -> Result<Vec<zed_resolve::GrantViolation>, Box<dyn Error>> {
    let mut interner = StringInterner::new();
    let mut graph = UnitGraph::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let dep_sym = interner.intern("dep");

    let mut units = Vec::new();
    let mut pkg_grants = String::new();
    for i in 0..8usize {
        let name = format!("u_{i}");
        let uid = graph.add_unit(vec![dep_sym, interner.intern(&name)]);
        let parsed = parse_module(FileId(i as u32), "go() -> int = now();\n", &mut interner);
        assert!(parsed.errors.is_empty());
        units.push((uid, vec!["dep".to_owned(), name], parsed));
        if omit_idx != Some(i) {
            let _ = write!(pkg_grants, "dep.u_{i}: port(Clock); ");
        }
    }
    let caller_uid = graph.add_unit(vec![interner.intern("caller")]);
    let mut caller_src = String::new();
    for i in 0..8usize {
        let _ = writeln!(caller_src, "import dep.u_{i};");
    }
    caller_src.push_str("run() -> int = u_0.go()");
    for i in 1..8usize {
        let _ = write!(caller_src, " + u_{i}.go()");
    }
    caller_src.push_str(";\n");
    let caller_p = parse_module(FileId(100), &caller_src, &mut interner);
    assert!(caller_p.errors.is_empty(), "{:?}", caller_p.errors);
    units.push((caller_uid, vec!["caller".to_owned()], caller_p));

    let root_uid = graph.add_unit(vec![interner.intern("main")]);
    let root_p = parse_module(
        FileId(101),
        "import caller;\nmain() -> int = caller.run();\n",
        &mut interner,
    );
    assert!(root_p.errors.is_empty());
    units.push((root_uid, vec!["main".to_owned()], root_p));

    let ws_inputs: Vec<_> = units
        .iter()
        .map(|(u, _, p)| WorkspaceUnitInput {
            unit: *u,
            arena: &p.arena,
            top_decls: &p.top_decls,
        })
        .collect();
    let ws = resolve_workspace(&mut graph, &ws_inputs, &interner, &prelude);
    let root_m = parse_manifest(FileId(200), "grants = \"dep: port(Clock);\";\n")
        .map_err(|e| format!("{e:?}"))?;
    let caller_m = parse_manifest(FileId(201), &format!("grants = \"{pkg_grants}\";\n"))
        .map_err(|e| format!("{e:?}"))?;
    let g_inputs = single_pkg_grant_inputs(&units, &caller_m);

    Ok(check_package_grants(
        root_uid,
        Some(&root_m),
        GrantPolicy::DependenciesOnly,
        &graph,
        &ws,
        &g_inputs,
        &interner,
    ))
}

#[test]
fn many_grant_lines_one_pkg_all_granted_and_one_missing() -> TestRes {
    let v_ok = run_single_pkg_lines_case(None)?;
    assert!(v_ok.is_empty(), "expected 0 violations: {v_ok:?}");

    let v_miss = run_single_pkg_lines_case(Some(5))?;
    assert_eq!(v_miss.len(), 1, "expected exactly 1 violation: {v_miss:?}");
    assert_eq!(v_miss[0].unit_path, "dep.u_5");
    assert_eq!(v_miss[0].denying_package.as_deref(), Some("caller"));
    Ok(())
}

struct MultiPkgFixture {
    interner: StringInterner,
    graph: UnitGraph,
    units: Vec<(zed_resolve::UnitId, Vec<String>, zed_syntax::ParseOutput)>,
    root_uid: zed_resolve::UnitId,
    ws: zed_resolve::ResolvedWorkspace,
}

fn build_multi_pkg_fixture() -> MultiPkgFixture {
    let mut interner = StringInterner::new();
    let mut graph = UnitGraph::new();
    let prelude = PreludeConfig::standard(&mut interner);

    let mut units = Vec::new();
    for i in 0..4usize {
        let name = format!("t{i}");
        let uid = graph.add_unit(vec![interner.intern(&name)]);
        let src = "@capability(\"clock\");\ngo() -> int = now();\n";
        let p = parse_module(FileId(i as u32), src, &mut interner);
        assert!(p.errors.is_empty());
        units.push((uid, vec![name], p));
    }
    let call_all = "import t0;\nimport t1;\nimport t2;\nimport t3;\nrun() -> int = t0.go() + t1.go() + t2.go() + t3.go();\n";
    for (k, pname) in ["p0", "p1", "p2"].iter().enumerate() {
        let uid = graph.add_unit(vec![interner.intern(pname)]);
        let p = parse_module(FileId(10 + k as u32), call_all, &mut interner);
        assert!(p.errors.is_empty());
        units.push((uid, vec![(*pname).to_owned()], p));
    }
    let root_uid = graph.add_unit(vec![interner.intern("main")]);
    let root_p = parse_module(
        FileId(20),
        "import p0;\nimport p1;\nimport p2;\nmain() -> int = p0.run() + p1.run() + p2.run();\n",
        &mut interner,
    );
    assert!(root_p.errors.is_empty());
    units.push((root_uid, vec!["main".to_owned()], root_p));

    let ws_in: Vec<_> = units
        .iter()
        .map(|(u, _, p)| WorkspaceUnitInput {
            unit: *u,
            arena: &p.arena,
            top_decls: &p.top_decls,
        })
        .collect();
    let ws = resolve_workspace(&mut graph, &ws_in, &interner, &prelude);
    MultiPkgFixture {
        interner,
        graph,
        units,
        root_uid,
        ws,
    }
}

fn multi_pkg_inputs<'a>(
    fx: &'a MultiPkgFixture,
    pkg_ms: [&'a zed_resolve::PackageManifest; 3],
) -> Vec<UnitGrantInput<'a>> {
    fx.units
        .iter()
        .enumerate()
        .map(|(idx, (u, path, p))| {
            let (pkg_id, own_m, is_dep) = if idx < 4 {
                ((10 + idx) as u32, None, true)
            } else if idx < 7 {
                ((idx - 3) as u32, Some(pkg_ms[idx - 4]), true)
            } else {
                (0, None, false)
            };
            UnitGrantInput {
                unit: *u,
                path,
                arena: &p.arena,
                top_decls: &p.top_decls,
                package_id: pkg_id,
                own_manifest: own_m,
                is_dependency: is_dep,
                is_prelude: false,
            }
        })
        .collect()
}

#[test]
fn multi_package_per_denier_fallback_matches_exact_witnesses() -> TestRes {
    // 4 allow-set buckets (`[0,1,2]`, `[0,1]`, `[0,2]`, `[0]`) across 3 packages (`p0..p2`),
    // exercising `resolve_cap_targets_per_pkg` and `resolve_fallback_per_pkg`.
    let fx = build_multi_pkg_fixture();
    let root_m = parse_manifest(
        FileId(30),
        "grants = \"t0: clock; t1: clock; t2: clock; t3: clock;\";\n",
    )
    .map_err(|e| format!("{e:?}"))?;
    let m0 = parse_manifest(
        FileId(31),
        "grants = \"t0: clock; t0: port(Clock); t1: clock; t2: clock; t3: clock;\";\n",
    )
    .map_err(|e| format!("{e:?}"))?;
    let m1 = parse_manifest(FileId(32), "grants = \"t0: clock; t1: clock;\";\n")
        .map_err(|e| format!("{e:?}"))?;
    let m2 = parse_manifest(FileId(33), "grants = \"t0: clock; t2: clock;\";\n")
        .map_err(|e| format!("{e:?}"))?;
    let g_in = multi_pkg_inputs(&fx, [&m0, &m1, &m2]);

    let viols = check_package_grants(
        fx.root_uid,
        Some(&root_m),
        GrantPolicy::DependenciesOnly,
        &fx.graph,
        &fx.ws,
        &g_in,
        &fx.interner,
    );
    assert_eq!(viols.len(), 6, "expected 6 violations: {viols:?}");
    assert!(!viols.iter().any(|v| v.unit_path == "t0"));
    for (target, denier) in [("t1", "p2"), ("t2", "p1"), ("t3", "p1")] {
        assert!(
            viols
                .iter()
                .filter(|v| v.unit_path == target)
                .all(|v| v.denying_package.as_deref() == Some(denier))
        );
    }

    let mut m0_dup = m0;
    m0_dup.grants.push(zed_resolve::GrantEntry {
        target: vec!["t0".to_owned()],
        capabilities: std::collections::BTreeSet::from([zed_resolve::Capability::Port(
            "Clock".to_owned(),
        )]),
        span: zed_span::Span::new(
            zed_span::FileId(31),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        ),
    });
    let ghost_path = vec!["ghost".to_owned()];
    let mut g_in_dup = multi_pkg_inputs(&fx, [&m0_dup, &m1, &m2]);
    g_in_dup.push(UnitGrantInput {
        unit: zed_resolve::UnitId(999),
        path: &ghost_path,
        arena: &fx.units[0].2.arena,
        top_decls: &fx.units[0].2.top_decls,
        package_id: 999,
        own_manifest: None,
        is_dependency: true,
        is_prelude: false,
    });
    let viols_dup = check_package_grants(
        fx.root_uid,
        Some(&root_m),
        GrantPolicy::DependenciesOnly,
        &fx.graph,
        &fx.ws,
        &g_in_dup,
        &fx.interner,
    );
    assert_eq!(
        viols_dup.len(),
        6,
        "duplicate prefix/ghost must not alter result"
    );
    Ok(())
}
