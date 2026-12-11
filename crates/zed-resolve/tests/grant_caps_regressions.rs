//! Regression tests for capability annotation decoding, fail-closed checks,
//! `with store(...)` facet enforcement, builtin capability coverage, canonical
//! grant aliasing (`port(...)` <-> short names), and typed manifest/pin errors.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, CapabilityParseError, GrantPolicy, GrantViolation, GrantsParseError,
    InvalidPinKind, PathParseError, PinKind, PreludeConfig, UnitGrantInput, UnitGraph,
    WorkspaceUnitInput, builtin_call_capability, check_package_grants, parse_dotted_name,
    parse_grants_str, parse_manifest, resolve_workspace, unescape_zed_string,
};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn prelude_with_cap_builtins(interner: &mut StringInterner) -> PreludeConfig {
    let mut prelude = PreludeConfig::standard(interner);
    for extra in [
        "run",
        "clock",
        "eprint",
        "deleteFile",
        "removeFile",
        "mkdir",
        "rmdir",
        "readDir",
        "envVar",
    ] {
        prelude.add_func(interner.intern(extra));
    }
    prelude
}

fn run_dep_grant_check(
    dep_src: &str,
    root_grants: Option<&str>,
) -> Result<Vec<GrantViolation>, Box<dyn Error>> {
    let mut interner = StringInterner::new();
    let dep_p = parse_module(FileId(0), dep_src, &mut interner);
    assert!(dep_p.errors.is_empty(), "dep errors: {:?}", dep_p.errors);
    let root_src = "import dep;\nmain() -> int = dep.go();\n";
    let root_p = parse_module(FileId(1), root_src, &mut interner);
    assert!(root_p.errors.is_empty(), "root errors: {:?}", root_p.errors);

    let mut graph = UnitGraph::new();
    let u_dep = graph.add_unit(vec![interner.intern("dep")]);
    let u_root = graph.add_unit(vec![interner.intern("main")]);
    let prelude = prelude_with_cap_builtins(&mut interner);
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

    let root_m = match root_grants {
        Some(g) => Some(
            parse_manifest(FileId(2), &format!("grants = \"{g}\";\n"))
                .map_err(|e| format!("manifest error: {e:?}"))?,
        ),
        None => None,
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
            own_manifest: None,
            is_dependency: false,
            is_prelude: false,
        },
    ];
    Ok(check_package_grants(
        u_root,
        root_m.as_ref(),
        GrantPolicy::DependenciesOnly,
        &graph,
        &ws,
        &inputs,
        &interner,
    ))
}

#[test]
fn unicode_triple_quoted_and_non_literal_foreign_annotations() -> TestRes {
    let unicode_dep =
        "@foreign(\"\\u{63}\", \"system\")\nsys: (Utf8String) -> int;\ngo() -> int = sys(\"x\");\n";
    let v_ungranted = run_dep_grant_check(unicode_dep, None)?;
    assert_eq!(
        v_ungranted.len(),
        1,
        "expected 1 violation: {v_ungranted:?}"
    );
    assert_eq!(
        v_ungranted[0].capability,
        Capability::Foreign("c".to_owned())
    );

    let v_granted = run_dep_grant_check(unicode_dep, Some("dep: foreign(c);"))?;
    assert!(v_granted.is_empty(), "expected 0 violations: {v_granted:?}");

    let triple_dep = "@foreign(\"\"\"c\"\"\", \"system\")\nsys: (Utf8String) -> int;\ngo() -> int = sys(\"x\");\n";
    let v_triple_ok = run_dep_grant_check(triple_dep, Some("dep: foreign(c);"))?;
    assert!(
        v_triple_ok.is_empty(),
        "triple-quoted foreign must match grant: {v_triple_ok:?}"
    );

    let non_lit_dep = "local LIB = \"c\";\n@foreign(LIB, \"system\")\nsys: (Utf8String) -> int;\ngo() -> int = sys(\"x\");\n";
    let v_non_lit = run_dep_grant_check(non_lit_dep, Some("dep: foreign(c);"))?;
    assert_eq!(
        v_non_lit.len(),
        1,
        "non-literal @foreign must fail closed: {v_non_lit:?}"
    );
    assert_eq!(
        v_non_lit[0].capability,
        Capability::Foreign("<undecodable>".to_owned())
    );

    let bad_cap_dep = "@capability(123)\ngo() -> int = 1;\n";
    let v_bad_cap = run_dep_grant_check(bad_cap_dep, Some("dep: clock;"))?;
    assert_eq!(v_bad_cap.len(), 1);
    assert_eq!(
        v_bad_cap[0].capability,
        Capability::Named("<undecodable>".to_owned())
    );
    Ok(())
}

#[test]
fn with_store_facet_requires_store_grant() -> TestRes {
    let store_dep = "\
local rows() -> [int] = [];
orders = rows() with store(postgres(url: \"db\"));
go() -> int = len(orders);
";
    let v_denied = run_dep_grant_check(store_dep, None)?;
    assert_eq!(
        v_denied.len(),
        1,
        "expected Store(postgres) violation: {v_denied:?}"
    );
    assert_eq!(
        v_denied[0].capability,
        Capability::Store("postgres".to_owned())
    );

    let v_ok = run_dep_grant_check(store_dep, Some("dep: store(postgres);"))?;
    assert!(
        v_ok.is_empty(),
        "expected 0 violations when store(postgres) granted: {v_ok:?}"
    );

    let dyn_store_dep = "\
local rows() -> [int] = [];
orders = rows() with store(123);
go() -> int = len(orders);
";
    let v_dyn = run_dep_grant_check(dyn_store_dep, Some("dep: store(postgres);"))?;
    assert_eq!(v_dyn.len(), 1);
    assert_eq!(
        v_dyn[0].capability,
        Capability::Store("<unknown>".to_owned())
    );

    // Cover bare-name backend `with store(sqlite)` and non-store facet `with bound(8)`.
    let named_store_dep = "\
local rows() -> [int] = [];
orders = (rows() with bound(8)) with store(sqlite);
go() -> int = len(orders);
";
    let v_named = run_dep_grant_check(named_store_dep, None)?;
    assert_eq!(v_named.len(), 1);
    assert_eq!(
        v_named[0].capability,
        Capability::Store("sqlite".to_owned())
    );
    assert!(run_dep_grant_check(named_store_dep, Some("dep: store(sqlite);"))?.is_empty());
    Ok(())
}

#[test]
fn builtin_capabilities_and_spec_vs_legacy_grant_equivalence() -> TestRes {
    let v_run = run_dep_grant_check("go() -> int = run([\"sh\", \"-c\", \"x\"]);\n", None)?;
    assert_eq!(v_run.len(), 1);
    assert_eq!(v_run[0].capability, Capability::Port("Process".to_owned()));
    assert!(
        run_dep_grant_check(
            "go() -> int = run([\"sh\"]);\n",
            Some("dep: port(Process);")
        )?
        .is_empty()
    );
    assert!(run_dep_grant_check("go() -> int = run([\"sh\"]);\n", Some("dep: proc;"))?.is_empty());

    let v_clock = run_dep_grant_check("go() -> int = clock(period: 1);\n", None)?;
    assert_eq!(v_clock.len(), 1);
    assert_eq!(v_clock[0].capability, Capability::Port("Clock".to_owned()));
    assert!(run_dep_grant_check("go() -> int = now();\n", Some("dep: port(Clock);"))?.is_empty());
    assert!(run_dep_grant_check("go() -> int = now();\n", Some("dep: clock;"))?.is_empty());

    let v_del = run_dep_grant_check("go() -> int = deleteFile(\"a\");\n", None)?;
    assert_eq!(v_del.len(), 1);
    assert_eq!(v_del[0].capability, Capability::Port("Files".to_owned()));
    assert!(
        run_dep_grant_check(
            "go() -> int = deleteFile(\"a\");\n",
            Some("dep: port(Files);")
        )?
        .is_empty()
    );
    assert!(
        run_dep_grant_check("go() -> int = deleteFile(\"a\");\n", Some("dep: fs;"))?.is_empty()
    );

    assert_eq!(
        builtin_call_capability("eprint"),
        Some(Capability::Named("stdio".to_owned()))
    );
    assert_eq!(
        builtin_call_capability("envVar"),
        Some(Capability::Named("env".to_owned()))
    );
    assert_eq!(
        builtin_call_capability("removeFile"),
        Some(Capability::Port("Files".to_owned()))
    );
    assert_eq!(
        builtin_call_capability("mkdir"),
        Some(Capability::Port("Files".to_owned()))
    );
    assert_eq!(
        builtin_call_capability("rmdir"),
        Some(Capability::Port("Files".to_owned()))
    );
    assert_eq!(
        builtin_call_capability("readDir"),
        Some(Capability::Port("Files".to_owned()))
    );
    Ok(())
}

#[test]
fn manifest_unicode_escape_and_typed_parse_errors() -> TestRes {
    let m = parse_manifest(FileId(0), "version = \"0.\\u{31}.0\";\n")
        .map_err(|e| format!("expected unicode escape in manifest to parse: {e:?}"))?;
    assert_eq!(m.version.as_deref(), Some("0.1.0"));
    assert_eq!(unescape_zed_string("\"\"\"ok\"\"\"").as_deref(), Ok("ok"));

    assert_eq!(Capability::parse(""), Err(CapabilityParseError::Empty));
    assert!(matches!(
        Capability::parse("foreign(<undecodable>)"),
        Err(CapabilityParseError::InvalidArg {
            kind: "foreign",
            ..
        })
    ));
    assert!(matches!(
        Capability::parse("123bad"),
        Err(CapabilityParseError::Invalid(_))
    ));
    assert_eq!(parse_dotted_name(""), Err(PathParseError::Empty));
    assert!(matches!(
        parse_dotted_name("a.1bad"),
        Err(PathParseError::InvalidSegment { .. })
    ));
    assert!(matches!(
        parse_grants_str("missing_colon", Span::synthetic()),
        Err(GrantsParseError::MissingColon(_))
    ));
    assert!(matches!(
        parse_grants_str("a.b: ;", Span::synthetic()),
        Err(GrantsParseError::Capability(CapabilityParseError::Empty))
    ));
    assert_eq!(
        PinKind::parse("bad!kind"),
        Err(InvalidPinKind("bad!kind".to_owned()))
    );
    Ok(())
}

#[test]
fn expression_level_capability_annotation_requires_grant() -> TestRes {
    let src = "go() -> int = @port(\"Clock\") 1;\n";
    let viols = run_dep_grant_check(src, None)?;
    assert_eq!(viols.len(), 1, "expected 1 violation: {viols:?}");
    assert_eq!(viols[0].capability, Capability::Port("Clock".to_owned()));
    assert!(run_dep_grant_check(src, Some("dep: port(Clock);"))?.is_empty());
    assert!(run_dep_grant_check(src, Some("dep: clock;"))?.is_empty());
    Ok(())
}

#[test]
fn non_zero_arity_user_pmu_overload_does_not_falsely_demand_pmu_port() -> TestRes {
    let run_check =
        |helper_src: &str, dep_src: &str| -> Result<Vec<GrantViolation>, Box<dyn Error>> {
            let mut interner = StringInterner::new();
            let helper_p = parse_module(FileId(0), helper_src, &mut interner);
            assert!(helper_p.errors.is_empty(), "helper: {:?}", helper_p.errors);
            let dep_p = parse_module(FileId(1), dep_src, &mut interner);
            assert!(dep_p.errors.is_empty(), "dep: {:?}", dep_p.errors);
            let root_p = parse_module(
                FileId(2),
                "import dep;\nmain() -> int = dep.go();\n",
                &mut interner,
            );
            assert!(root_p.errors.is_empty(), "root: {:?}", root_p.errors);

            let mut graph = UnitGraph::new();
            let u_helper = graph.add_unit(vec![interner.intern("helper")]);
            let u_dep = graph.add_unit(vec![interner.intern("dep")]);
            let u_root = graph.add_unit(vec![interner.intern("main")]);
            let mut prelude = prelude_with_cap_builtins(&mut interner);
            for pmu_fn in ["pmu_open", "heap_alloc_bytes", "heap_live_objects"] {
                prelude.add_func(interner.intern(pmu_fn));
            }
            let ws = resolve_workspace(
                &mut graph,
                &[
                    WorkspaceUnitInput {
                        unit: u_helper,
                        arena: &helper_p.arena,
                        top_decls: &helper_p.top_decls,
                    },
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
            let helper_path = vec!["helper".to_owned()];
            let dep_path = vec!["dep".to_owned()];
            let root_path = vec!["main".to_owned()];
            let inputs = [
                UnitGrantInput {
                    unit: u_helper,
                    path: &helper_path,
                    arena: &helper_p.arena,
                    top_decls: &helper_p.top_decls,
                    package_id: 1,
                    own_manifest: None,
                    is_dependency: true,
                    is_prelude: false,
                },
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
                    own_manifest: None,
                    is_dependency: false,
                    is_prelude: false,
                },
            ];
            Ok(check_package_grants(
                u_root,
                None,
                GrantPolicy::DependenciesOnly,
                &graph,
                &ws,
                &inputs,
                &interner,
            ))
        };

    let helper = concat!(
        "heap_alloc_bytes(a: int, b: int) -> int = a + b;\n",
        "heap_live_objects(a: int) -> int = a;\n",
        "pmu_open(a: int) -> int = a;\n",
    );
    // 1. Imported 1-/2-arg user functions colliding with 0-arg prelude PMU builtins must NOT demand `port(Pmu)`.
    let ok_dep = concat!(
        "import helper.{heap_alloc_bytes, heap_live_objects, pmu_open};\n",
        "go() -> int = heap_alloc_bytes(1, 2) + heap_live_objects(3) + pmu_open(4);\n",
    );
    let viols_ok = run_check(helper, ok_dep)?;
    assert!(
        viols_ok.is_empty(),
        "false-positive Pmu demand: {viols_ok:?}"
    );

    // 2. Negative control: 0-arg call in the same overload set STILL demands `port(Pmu)`.
    let pmu_dep = concat!(
        "import helper.{heap_alloc_bytes};\n",
        "go() -> int = heap_alloc_bytes();\n",
    );
    let viols_pmu = run_check(helper, pmu_dep)?;
    assert_eq!(viols_pmu.len(), 1, "expected Pmu demand: {viols_pmu:?}");
    assert_eq!(viols_pmu[0].capability, Capability::Port("Pmu".to_owned()));

    // 3. Negative control: non-empty args WITHOUT any user def still fails closed and demands `port(Pmu)`.
    let no_user_dep = "go() -> int = heap_alloc_bytes(1);\n";
    let viols_no_user = run_check("unused() -> int = 0;\n", no_user_dep)?;
    assert_eq!(
        viols_no_user.len(),
        1,
        "expected fail-closed Pmu: {viols_no_user:?}"
    );
    assert_eq!(
        viols_no_user[0].capability,
        Capability::Port("Pmu".to_owned())
    );

    // 4. Transitive capabilities of the non-zero-arg user callee are still propagated without false Pmu.
    let cap_helper = "heap_alloc_bytes(a: int) -> int = clock() + a;\n";
    let cap_dep = concat!(
        "import helper.{heap_alloc_bytes};\n",
        "go() -> int = heap_alloc_bytes(7);\n",
    );
    let viols_cap = run_check(cap_helper, cap_dep)?;
    assert_eq!(
        viols_cap.len(),
        1,
        "expected only Clock demand: {viols_cap:?}"
    );
    assert_eq!(
        viols_cap[0].capability,
        Capability::Port("Clock".to_owned())
    );
    Ok(())
}
