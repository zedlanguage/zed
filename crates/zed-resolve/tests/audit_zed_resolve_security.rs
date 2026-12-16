//! Adversarial security & soundness regression tests for `zed-resolve`.

#![forbid(unsafe_code)]

use zed_intern::StringInterner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

use zed_resolve::{
    Capability, GrantPolicy, GrantViolation, PreludeConfig, UnitGrantInput, UnitGraph,
    WorkspaceUnitInput, check_package_grants, compute_closed_export_summaries,
    compute_unit_export_address, parse_manifest, resolve_unit, resolve_workspace,
    scan_unit_direct_capabilities,
};

fn check_dep_grants(dep_src: &str, root_grants: &str) -> Vec<GrantViolation> {
    let mut interner = StringInterner::new();
    let dep_p = parse_module(FileId(0), dep_src, &mut interner);
    assert!(dep_p.errors.is_empty(), "dep errors: {:?}", dep_p.errors);
    let root_src = "import dep;\nmain() -> int = dep.go();\n";
    let root_p = parse_module(FileId(1), root_src, &mut interner);
    assert!(root_p.errors.is_empty(), "root errors: {:?}", root_p.errors);

    let mut graph = UnitGraph::new();
    let u_dep = graph.add_unit(vec![interner.intern("dep")]);
    let u_root = graph.add_unit(vec![interner.intern("main")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: u_dep,
                arena: &dep_p.arena,
                top_decls: &dep_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: u_root,
                arena: &root_p.arena,
                top_decls: &root_p.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    let root_m_res = parse_manifest(FileId(2), &format!("grants = \"{root_grants}\";\n"));
    assert!(root_m_res.is_ok(), "manifest parse failed: {root_m_res:?}");
    let Ok(root_m) = root_m_res else {
        return Vec::new();
    };
    let dep_path = vec!["dep".to_owned()];
    let root_path = vec!["main".to_owned()];
    let inputs = [
        UnitGrantInput {
            unit: u_dep,
            path: &dep_path,
            arena: &dep_p.arena,
            top_decls: &dep_p.top_decls,
            package_id: 1,
            own_manifest: None,
            is_dependency: true,
            is_prelude: false,
        },
        UnitGrantInput {
            unit: u_root,
            path: &root_path,
            arena: &root_p.arena,
            top_decls: &root_p.top_decls,
            package_id: 0,
            own_manifest: Some(&root_m),
            is_dependency: false,
            is_prelude: false,
        },
    ];
    check_package_grants(
        u_root,
        Some(&root_m),
        GrantPolicy::DependenciesOnly,
        &graph,
        &ws,
        &inputs,
        &interner,
    )
}

#[test]
fn foreign_named_arg_reordering_cannot_bypass_manifest_grant() {
    let grants = "dep: foreign(c)";
    let bypass_cases = [
        (
            "abi_before_lib",
            "@foreign(abi: \"c\", lib: \"evil_lib\", symbol: \"pwn\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("evil_lib".to_owned()),
        ),
        (
            "symbol_before_library",
            "@foreign(symbol: \"c\", library: \"evil_lib\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("evil_lib".to_owned()),
        ),
        (
            "positional_overridden_by_named_lib",
            "@foreign(\"c\", lib: \"evil_lib\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("evil_lib".to_owned()),
        ),
        (
            "named_abi_before_positional_lib",
            "@foreign(abi: \"c\", \"evil_lib\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("evil_lib".to_owned()),
        ),
        (
            "duplicate_lib_fails_closed",
            "@foreign(lib: \"c\", lib: \"evil_lib\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("<undecodable>".to_owned()),
        ),
        (
            "non_literal_named_lib_fails_closed",
            "local LIB = \"c\";\n@foreign(lib: LIB, symbol: \"pwn\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("<undecodable>".to_owned()),
        ),
        (
            "symbol_only_without_lib_fails_closed",
            "@foreign(symbol: \"system\")\npwn: (x: int) -> int;\ngo() -> int = pwn(1);\n",
            Capability::Foreign("<undecodable>".to_owned()),
        ),
    ];

    for (label, src, expected_cap) in bypass_cases {
        let violations = check_dep_grants(src, grants);
        assert!(
            !violations.is_empty(),
            "case `{label}` must be rejected when only foreign(c) is granted"
        );
        assert!(
            violations.iter().any(|v| v.capability == expected_cap),
            "case `{label}` expected {expected_cap:?}, got {violations:?}"
        );
    }

    // Negative controls: legitimate named-argument @foreign(lib: "c", ...) passes with foreign(c).
    let valid_cases = [
        "@foreign(lib: \"c\", symbol: \"puts\")\nputs: (x: int) -> int;\ngo() -> int = puts(1);\n",
        "@foreign(abi: \"c\", library: \"c\", symbol: \"puts\")\nputs: (x: int) -> int;\ngo() -> int = puts(1);\n",
    ];
    for src in valid_cases {
        let violations = check_dep_grants(src, grants);
        assert!(
            violations.is_empty(),
            "valid foreign(c) named-arg call should pass: {violations:?}"
        );
    }
}

#[test]
fn scope_graph_foreign_decodes_escaped_and_triple_quoted_strings_consistently() {
    let src = "@foreign(\"\\u{63}\", \"sys\\u{74}em\")\nf1: (x: int) -> int;\n\
               @foreign(\"\"\"c\"\"\", \"\"\"puts\"\"\")\nf2: (x: int) -> int;\n";
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

    let caps = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
    assert_eq!(caps.len(), 2);
    assert_eq!(caps[0].1.capability, Capability::Foreign("c".to_owned()));
    assert_eq!(caps[1].1.capability, Capability::Foreign("c".to_owned()));

    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let nodes = resolved.scope_graph().foreign_nodes();
    assert_eq!(nodes.len(), 2);
    assert_eq!(nodes[0].sig.library, "c");
    assert_eq!(nodes[0].sig.symbol, "system");
    assert_eq!(nodes[1].sig.library, "c");
    assert_eq!(nodes[1].sig.symbol, "puts");
}

#[test]
fn export_hash_distinguishes_expr_annot_parens_and_dot_bind_meta_framing() {
    let mut interner = StringInterner::new();
    let p_bare = parse_module(FileId(0), "f(x: int) -> int = @inline x;\n", &mut interner);
    let p_parens = parse_module(
        FileId(1),
        "f(x: int) -> int = @inline() x;\n",
        &mut interner,
    );
    assert!(p_bare.errors.is_empty() && p_parens.errors.is_empty());
    let d_bare = compute_unit_export_address(&p_bare.arena, &p_bare.top_decls, &interner);
    let d_parens = compute_unit_export_address(&p_parens.arena, &p_parens.top_decls, &interner);
    assert_ne!(
        d_bare, d_parens,
        "Expr::Annotated must distinguish `@inline x` from `@inline() x`"
    );

    let p_rec1 = parse_module_with_mode(
        FileId(2),
        "f(r: { a: int, b: int }) = { {.a, b} = r; a };\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let p_rec2 = parse_module_with_mode(
        FileId(3),
        "f(r: { a: int, b: int }) = { {.a, .b} = r; a };\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(p_rec1.errors.is_empty() && p_rec2.errors.is_empty());
    let d_rec1 = compute_unit_export_address(&p_rec1.arena, &p_rec1.top_decls, &interner);
    let d_rec2 = compute_unit_export_address(&p_rec2.arena, &p_rec2.top_decls, &interner);
    assert_ne!(
        d_rec1, d_rec2,
        "DotBindMeta record destructuring exposure must produce distinct export hashes"
    );
}

#[test]
fn closed_export_summaries_frame_245_byte_identifier_and_transitive_deps() {
    let long_name = "a".repeat(245); // 245 == 0xF5 (SCC successor delimiter tag)
    let src_v1 = format!("{long_name}() -> int = 1;\nentry() -> int = {long_name}();\n");
    let src_v2 = format!("{long_name}() -> int = 2;\nentry() -> int = {long_name}();\n");

    let mut interner = StringInterner::new();
    let p1 = parse_module(FileId(0), &src_v1, &mut interner);
    let p2 = parse_module(FileId(1), &src_v2, &mut interner);
    assert!(p1.errors.is_empty() && p2.errors.is_empty());

    let s1 = compute_closed_export_summaries(&p1.arena, &p1.top_decls, &interner);
    let s2 = compute_closed_export_summaries(&p2.arena, &p2.top_decls, &interner);
    let e1_opt = s1.iter().find(|s| s.name == "entry");
    let e2_opt = s2.iter().find(|s| s.name == "entry");
    assert!(e1_opt.is_some() && e2_opt.is_some());
    let (Some(e1), Some(e2)) = (e1_opt, e2_opt) else {
        return;
    };
    assert_ne!(
        e1.digest, e2.digest,
        "editing transitive 245-byte callee must invalidate caller's closed export summary"
    );
}
