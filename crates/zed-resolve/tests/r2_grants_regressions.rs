//! Soundness regression tests for `R2-03` transitive capability grant paths:
//! same-package sibling calls, diamond import bypass blocking, unreached
//! importer non-false-positive verification, and multi-denier 2-hop chains.

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, PackageManifest, PreludeConfig, UnitGrantInput, UnitGraph, UnitId,
    WorkspaceUnitInput, check_package_grants, parse_manifest, resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

fn make_grant_input<'a>(
    unit: UnitId,
    path: &'a [String],
    parsed: &'a ParseOutput,
    package_id: u32,
    own_manifest: Option<&'a PackageManifest>,
    is_dependency: bool,
) -> UnitGrantInput<'a> {
    UnitGrantInput {
        unit,
        path,
        arena: &parsed.arena,
        top_decls: &parsed.top_decls,
        package_id,
        own_manifest,
        is_dependency,
        is_prelude: false,
    }
}

fn ws_in(unit: UnitId, parsed: &ParseOutput) -> WorkspaceUnitInput<'_> {
    WorkspaceUnitInput {
        unit,
        arena: &parsed.arena,
        top_decls: &parsed.top_decls,
    }
}

#[test]
fn grants_allow_same_package_siblings_and_block_diamond_bypass() {
    let mut interner = StringInterner::new();

    // Case 1: Same-package sibling (`vendor.geo.api` -> `vendor.geo.helper`, same `package_id: 1`).
    let helper_p = parse_module(FileId(0), "tick() -> int = now();\n", &mut interner);
    let api_p = parse_module(
        FileId(1),
        "import vendor.geo.helper;\nread_ts() -> int = helper.tick();\n",
        &mut interner,
    );
    let root_p = parse_module(
        FileId(2),
        "import vendor.geo.api;\nmain() -> int = api.read_ts();\n",
        &mut interner,
    );
    assert!(helper_p.errors.is_empty() && api_p.errors.is_empty() && root_p.errors.is_empty());

    let mut graph = UnitGraph::new();
    let u_helper = graph.add_unit(vec![
        interner.intern("vendor"),
        interner.intern("geo"),
        interner.intern("helper"),
    ]);
    let u_api = graph.add_unit(vec![
        interner.intern("vendor"),
        interner.intern("geo"),
        interner.intern("api"),
    ]);
    let u_root = graph.add_unit(vec![interner.intern("main")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[
            ws_in(u_helper, &helper_p),
            ws_in(u_api, &api_p),
            ws_in(u_root, &root_p),
        ],
        &interner,
        &prelude,
    );

    let root_m = parse_manifest(FileId(10), "grants = \"vendor.geo: clock;\";\n").unwrap();
    let geo_empty_m = parse_manifest(FileId(11), "version = \"0.1.0\";\n").unwrap();
    let p_helper = vec!["vendor".to_owned(), "geo".to_owned(), "helper".to_owned()];
    let p_api = vec!["vendor".to_owned(), "geo".to_owned(), "api".to_owned()];
    let p_root = vec!["main".to_owned()];
    let sibling_inputs = [
        make_grant_input(u_helper, &p_helper, &helper_p, 1, Some(&geo_empty_m), true),
        make_grant_input(u_api, &p_api, &api_p, 1, Some(&geo_empty_m), true),
        make_grant_input(u_root, &p_root, &root_p, 0, None, false),
    ];
    let v_sib = check_package_grants(
        u_root,
        Some(&root_m),
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &sibling_inputs,
        &interner,
    );
    assert!(
        v_sib.is_empty(),
        "same-package sibling must not be denied by own manifest: {v_sib:?}"
    );

    // Case 2: Diamond import bypass (`dep_a` grants `dep_c`, `dep_b` denies `dep_c`).
    let mut i2 = StringInterner::new();
    let c_p = parse_module(
        FileId(0),
        "@capability(\"fs\");\ntick() -> int = now();\n",
        &mut i2,
    );
    let a_p = parse_module(
        FileId(1),
        "import dep_c;\nrun() -> int = dep_c.tick();\n",
        &mut i2,
    );
    let b_p = parse_module(
        FileId(2),
        "import dep_c;\nrun() -> int = dep_c.tick();\n",
        &mut i2,
    );
    let m_calls_b = parse_module(
        FileId(3),
        "import dep_a;\nimport dep_b;\nmain() -> int = dep_b.run();\n",
        &mut i2,
    );
    let m_calls_a = parse_module(
        FileId(4),
        "import dep_b;\nimport dep_a;\nmain() -> int = dep_a.run();\n",
        &mut i2,
    );
    assert!(
        c_p.errors.is_empty()
            && a_p.errors.is_empty()
            && b_p.errors.is_empty()
            && m_calls_b.errors.is_empty()
            && m_calls_a.errors.is_empty()
    );

    let root_all = parse_manifest(FileId(20), "grants = \"dep_c: clock, fs;\";\n").unwrap();
    let dep_a_m = parse_manifest(FileId(21), "grants = \"dep_c: clock, fs;\";\n").unwrap();
    let dep_b_m = parse_manifest(FileId(22), "version = \"0.1.0\";\n").unwrap();
    let pc = vec!["dep_c".to_owned()];
    let pa = vec!["dep_a".to_owned()];
    let pb = vec!["dep_b".to_owned()];
    let pm = vec!["main".to_owned()];

    // 2a: Calls through denying `dep_b` MUST be rejected with `dep_b` + actual call chain.
    let mut g_b = UnitGraph::new();
    let uc = g_b.add_unit(vec![i2.intern("dep_c")]);
    let ua = g_b.add_unit(vec![i2.intern("dep_a")]);
    let ub = g_b.add_unit(vec![i2.intern("dep_b")]);
    let um = g_b.add_unit(vec![i2.intern("main")]);
    let prel2 = PreludeConfig::standard(&mut i2);
    let ws_b = resolve_workspace(
        &mut g_b,
        &[
            ws_in(uc, &c_p),
            ws_in(ua, &a_p),
            ws_in(ub, &b_p),
            ws_in(um, &m_calls_b),
        ],
        &i2,
        &prel2,
    );
    let inputs_b = [
        make_grant_input(uc, &pc, &c_p, 3, None, true),
        make_grant_input(ua, &pa, &a_p, 1, Some(&dep_a_m), true),
        make_grant_input(ub, &pb, &b_p, 2, Some(&dep_b_m), true),
        make_grant_input(um, &pm, &m_calls_b, 0, None, false),
    ];
    let v_diamond = check_package_grants(
        um,
        Some(&root_all),
        GrantPolicy::AllNonPrelude,
        &g_b,
        &ws_b,
        &inputs_b,
        &i2,
    );
    assert_eq!(
        v_diamond.len(),
        2,
        "expected clock + fs violations: {v_diamond:?}"
    );
    assert!(
        v_diamond
            .iter()
            .all(|v| v.denying_package.as_deref() == Some("dep_b"))
    );
    let clock_v = v_diamond
        .iter()
        .find(|v| v.capability == Capability::Named("clock".to_owned()))
        .unwrap();
    assert_eq!(
        clock_v.call_chain,
        vec![
            "main".to_owned(),
            "dep_b.run".to_owned(),
            "dep_c.tick".to_owned()
        ]
    );

    // 2b: `dep_b` imported first (denying), ONLY `dep_a.run()` called -> PASSES!
    let mut g_a = UnitGraph::new();
    let uc2 = g_a.add_unit(vec![i2.intern("dep_c")]);
    let ua2 = g_a.add_unit(vec![i2.intern("dep_a")]);
    let ub2 = g_a.add_unit(vec![i2.intern("dep_b")]);
    let um2 = g_a.add_unit(vec![i2.intern("main")]);
    let ws_a = resolve_workspace(
        &mut g_a,
        &[
            ws_in(uc2, &c_p),
            ws_in(ua2, &a_p),
            ws_in(ub2, &b_p),
            ws_in(um2, &m_calls_a),
        ],
        &i2,
        &prel2,
    );
    let inputs_a = [
        make_grant_input(uc2, &pc, &c_p, 3, None, true),
        make_grant_input(ua2, &pa, &a_p, 1, Some(&dep_a_m), true),
        make_grant_input(ub2, &pb, &b_p, 2, Some(&dep_b_m), true),
        make_grant_input(um2, &pm, &m_calls_a, 0, None, false),
    ];
    let v_unreached = check_package_grants(
        um2,
        Some(&root_all),
        GrantPolicy::AllNonPrelude,
        &g_a,
        &ws_a,
        &inputs_a,
        &i2,
    );
    assert!(
        v_unreached.is_empty(),
        "unreached importer dep_b must not cause false denial: {v_unreached:?}"
    );

    // Case 3: Multi-denier + 2-hop chain (`main` calls `dep_z` and `dep_b -> dep_mid -> dep_c`):
    // deterministic lexicographic winner `dep_b` (< `dep_z`) with full 4-node call chain.
    let mut i3 = StringInterner::new();
    let c3 = parse_module(
        FileId(0),
        "@capability(\"fs\");\ntick() -> int = now();\n",
        &mut i3,
    );
    let mid3 = parse_module(
        FileId(1),
        "import dep_c;\nfwd() -> int = dep_c.tick();\n",
        &mut i3,
    );
    let b3 = parse_module(
        FileId(2),
        "import dep_mid;\nrun() -> int = dep_mid.fwd();\n",
        &mut i3,
    );
    let z3 = parse_module(
        FileId(3),
        "import dep_c;\nrun() -> int = dep_c.tick();\n",
        &mut i3,
    );
    let m3 = parse_module(
        FileId(4),
        "import dep_z;\nimport dep_b;\nmain() -> int = dep_z.run() + dep_b.run();\n",
        &mut i3,
    );
    assert!(
        c3.errors.is_empty()
            && mid3.errors.is_empty()
            && b3.errors.is_empty()
            && z3.errors.is_empty()
            && m3.errors.is_empty()
    );
    let mut g3 = UnitGraph::new();
    let uc3 = g3.add_unit(vec![i3.intern("dep_c")]);
    let umid3 = g3.add_unit(vec![i3.intern("dep_mid")]);
    let ub3 = g3.add_unit(vec![i3.intern("dep_b")]);
    let uz3 = g3.add_unit(vec![i3.intern("dep_z")]);
    let um3 = g3.add_unit(vec![i3.intern("main")]);
    let prel3 = PreludeConfig::standard(&mut i3);
    let ws3 = resolve_workspace(
        &mut g3,
        &[
            ws_in(uc3, &c3),
            ws_in(umid3, &mid3),
            ws_in(ub3, &b3),
            ws_in(uz3, &z3),
            ws_in(um3, &m3),
        ],
        &i3,
        &prel3,
    );
    let pmid = vec!["dep_mid".to_owned()];
    let pz = vec!["dep_z".to_owned()];
    let mid_allow = parse_manifest(FileId(30), "grants = \"dep_c: clock, fs;\";\n").unwrap();
    let inputs3 = [
        make_grant_input(uc3, &pc, &c3, 4, None, true),
        make_grant_input(umid3, &pmid, &mid3, 3, Some(&mid_allow), true),
        make_grant_input(ub3, &pb, &b3, 2, Some(&dep_b_m), true),
        make_grant_input(uz3, &pz, &z3, 1, Some(&dep_b_m), true),
        make_grant_input(um3, &pm, &m3, 0, None, false),
    ];
    let v_multi = check_package_grants(
        um3,
        Some(&root_all),
        GrantPolicy::AllNonPrelude,
        &g3,
        &ws3,
        &inputs3,
        &i3,
    );
    assert_eq!(v_multi.len(), 2);
    assert!(
        v_multi
            .iter()
            .all(|v| v.denying_package.as_deref() == Some("dep_b")),
        "expected lexicographically smallest denier dep_b, got {v_multi:?}"
    );
    let multi_clock = v_multi
        .iter()
        .find(|v| v.capability == Capability::Named("clock".to_owned()))
        .unwrap();
    assert_eq!(
        multi_clock.call_chain,
        vec![
            "main".to_owned(),
            "dep_b.run".to_owned(),
            "dep_mid.fwd".to_owned(),
            "dep_c.tick".to_owned(),
        ]
    );
}
