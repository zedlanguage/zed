//! Comprehensive tests for `R2-03` canonical Tarjan SCC shortest import cycles,
//! `zed.manifest` parsing/validation, and explicit capability grant DAG checks.

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, ImportSpec, ImportTarget, ManifestError, PreludeConfig,
    UnitGrantInput, UnitGraph, WorkspaceUnitInput, canonical_import_cycles, check_package_grants,
    parse_manifest, resolve_workspace, scan_unit_direct_capabilities,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module;

#[test]
fn canonical_import_cycles_reports_shortest_cycle_order_independently() {
    let sp = |off: u32| Span::new(FileId(0), BytePos(off), BytePos(off + 4));
    let build = |insert_order: [&str; 4]| {
        let mut interner = StringInterner::new();
        let mut graph = UnitGraph::new();
        let mut ids = std::collections::BTreeMap::new();
        for name in insert_order {
            let sym = interner.intern(name);
            let uid = graph.add_unit(vec![sym]);
            ids.insert(name, (uid, sym));
        }
        let mk = |sym, off| ImportSpec {
            path: vec![sym],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: sp(off),
        };
        graph.add_import(ids["a"].0, mk(ids["b"].1, 10));
        graph.add_import(ids["b"].0, mk(ids["c"].1, 20));
        graph.add_import(ids["b"].0, mk(ids["a"].1, 30));
        graph.add_import(ids["c"].0, mk(ids["a"].1, 40));
        graph.add_import(ids["d"].0, mk(ids["d"].1, 50));
        (interner, graph)
    };

    let (i1, g1) = build(["a", "b", "c", "d"]);
    let (i2, g2) = build(["d", "c", "b", "a"]);
    let r1 = canonical_import_cycles(&g1, &i1);
    let r2 = canonical_import_cycles(&g2, &i2);
    assert_eq!(r1.len(), 2);
    assert_eq!(r2.len(), 2);
    assert_eq!(r1[0].format_chain(&i1), "a -> b -> a");
    assert_eq!(r2[0].format_chain(&i2), "a -> b -> a");
    assert!(!r1[0].is_self_import);
    assert_eq!(r1[0].edge_spans, vec![sp(10), sp(30)]);
    assert_eq!(r1[1].format_chain(&i1), "d -> d");
    assert_eq!(r2[1].format_chain(&i2), "d -> d");
    assert!(r1[1].is_self_import);
    assert_eq!(r1[1].edge_spans, vec![sp(50)]);

    let empty_i = StringInterner::new();
    assert!(canonical_import_cycles(&UnitGraph::new(), &empty_i).is_empty());

    // A3-27: Equal-length cycles `a -> b -> a` and `a -> c -> a` must always
    // report canonical `a -> b -> a` even when `a`'s import order is reversed.
    for c_first in [false, true] {
        let mut ti = StringInterner::new();
        let mut tg = UnitGraph::new();
        let sa = ti.intern("a");
        let sb = ti.intern("b");
        let sc = ti.intern("c");
        let ua = tg.add_unit(vec![sa]);
        let ub = tg.add_unit(vec![sb]);
        let uc = tg.add_unit(vec![sc]);
        let mk_t = |sym, off| ImportSpec {
            path: vec![sym],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: sp(off),
        };
        if c_first {
            tg.add_import(ua, mk_t(sc, 10));
            tg.add_import(ua, mk_t(sb, 20));
        } else {
            tg.add_import(ua, mk_t(sb, 10));
            tg.add_import(ua, mk_t(sc, 20));
        }
        tg.add_import(ub, mk_t(sa, 30));
        tg.add_import(uc, mk_t(sa, 40));
        let cyc = canonical_import_cycles(&tg, &ti);
        assert_eq!(cyc.len(), 1);
        assert_eq!(cyc[0].format_chain(&ti), "a -> b -> a");
    }
}

#[test]
fn parses_valid_manifest_and_rejects_every_malformed_manifest_case() {
    let valid = r#"
// Package manifest with all supported keys.
prelude = "std.prelude";
grants = "vendor.geo: stdio, fs, clock, foreign(c), store(postgres), port(Socket);";
compiler = "0.1.0";
options = "fast, counting";
cprefix = "geo2";
version = "1.4.0";
libraries = "sqlite: x86_64-linux = libsqlite3.so.0, aarch64-macos = libsqlite3.dylib;";
"#;
    let m = parse_manifest(FileId(0), valid).unwrap();
    assert_eq!(
        m.prelude,
        Some(vec!["std".to_owned(), "prelude".to_owned()])
    );
    assert_eq!(m.compiler.as_deref(), Some("0.1.0"));
    assert_eq!(m.options, vec!["fast".to_owned(), "counting".to_owned()]);
    assert_eq!(m.cprefix.as_deref(), Some("geo2"));
    assert_eq!(m.version.as_deref(), Some("1.4.0"));
    assert_eq!(m.libraries.len(), 1);

    let sub_unit = vec!["vendor".to_owned(), "geo".to_owned(), "shapes".to_owned()];
    let granted = m.granted_for_unit(&sub_unit);
    assert!(granted.contains(&Capability::Named("stdio".to_owned())));
    assert!(granted.contains(&Capability::Named("fs".to_owned())));
    assert!(granted.contains(&Capability::Named("clock".to_owned())));
    assert!(granted.contains(&Capability::Foreign("c".to_owned())));
    assert!(granted.contains(&Capability::Store("postgres".to_owned())));
    assert!(granted.contains(&Capability::Port("Socket".to_owned())));
    let added = m.format_grant_addition("app.net", &Capability::Named("net".to_owned()));
    assert!(added.contains("app.net: net;"));
    assert!(added.contains("vendor.geo:"));

    let esc = "version = \"1\\n\\r\\t\\\\\\\"2\";\noptions = \"\";\n";
    let m_esc = parse_manifest(FileId(0), esc).unwrap();
    assert_eq!(m_esc.version.as_deref(), Some("1\n\r\t\\\"2"));
    assert!(m_esc.options.is_empty());

    type ManifestPred = fn(&ManifestError) -> bool;
    let cases: &[(&str, ManifestPred)] = &[
        ("x = @;\n", |e| matches!(e, ManifestError::Syntax { .. })),
        ("f(x: int) -> int = x;\n", |e| {
            matches!(e, ManifestError::NonBindDecl { .. })
        }),
        ("local version = \"1\";\n", |e| {
            matches!(e, ManifestError::NonBindDecl { .. })
        }),
        ("_ = \"1\";\n", |e| {
            matches!(e, ManifestError::NonBindDecl { .. })
        }),
        (
            "grnts = \"a: stdio;\";\n",
            |e| matches!(e, ManifestError::UnknownKey { suggestion: Some(s), .. } if s == "grants"),
        ),
        ("version = \"1\";\nversion = \"2\";\n", |e| {
            matches!(e, ManifestError::DuplicateKey { .. })
        }),
        ("version = 42;\n", |e| {
            matches!(e, ManifestError::NonStringLiteral { .. })
        }),
        ("grants = \"bad_no_colon\";\n", |e| {
            matches!(e, ManifestError::InvalidGrant { .. })
        }),
        ("grants = \"a: ;\";\n", |e| {
            matches!(e, ManifestError::InvalidGrant { .. })
        }),
        ("grants = \"a: foreign(1bad);\";\n", |e| {
            matches!(e, ManifestError::InvalidGrant { .. })
        }),
        ("grants = \"a: 123;\";\n", |e| {
            matches!(e, ManifestError::InvalidGrant { .. })
        }),
        ("prelude = \"1bad\";\n", |e| {
            matches!(e, ManifestError::InvalidPrelude { .. })
        }),
        ("options = \"fast, fast\";\n", |e| {
            matches!(e, ManifestError::InvalidOption { .. })
        }),
        ("options = \"1bad\";\n", |e| {
            matches!(e, ManifestError::InvalidOption { .. })
        }),
        ("cprefix = \"Bad\";\n", |e| {
            matches!(e, ManifestError::InvalidCprefix { .. })
        }),
        ("cprefix = \"\";\n", |e| {
            matches!(e, ManifestError::InvalidCprefix { .. })
        }),
        ("libraries = \"c: x86_64-linux = libc.so.6;\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("libraries = \"bad_entry\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("libraries = \"1bad: x = y;\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("libraries = \"foo: badpair;\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("libraries = \"foo: a = , b = c;\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("libraries = \"foo: a = x, a = y;\";\n", |e| {
            matches!(e, ManifestError::InvalidLibrary { .. })
        }),
        ("version = \"\\q\";\n", |e| {
            matches!(e, ManifestError::Syntax { .. })
        }),
    ];
    for &(src, pred) in cases {
        let errs = parse_manifest(FileId(1), src).unwrap_err();
        assert!(
            errs.iter().any(pred),
            "expected matching ManifestError for `{src}`, got {errs:?}"
        );
        let _ = errs[0].span();
        assert!(!errs[0].to_string().is_empty());
    }
}

#[test]
fn checks_capability_grants_reachability_shadowing_and_transitive_chains() {
    let mut interner = StringInterner::new();
    let leaf_src = r#"
@foreign("c", "clock_get")
get_ts() -> int = now();
dead_net() -> int = connect(1);
@store("postgres")
@port("Socket")
@capability("fs")
@requires("rand")
extra_caps(m: int, d: int = now()) -> int {
    m.stdout <- 1;
    a = readFile(1) + randomBytes(1) + spawn(1) + getEnv(1) + println(1);
    b = m.files + m::files + m::args + [d][0];
    c = if true { { k: a } with { k = b } } else { { k: 0 } };
    f = (x: int = now()) -> x;
    el = (match b { n -> n }) else #err(e) -> e;
    lp = for it in 0..=2 where it > 0 { f(it) };
    return el + lp + c.k;
}
"#;
    let mid_src = r#"
import leaf;
call_leaf() -> int = leaf.get_ts();
"#;
    let root_src = r#"
import mid;
shadow_test() -> int {
    now = 10;
    return now;
}
main() -> int = mid.call_leaf() + shadow_test();
"#;
    let leaf_p = parse_module(FileId(0), leaf_src, &mut interner);
    let mid_p = parse_module(FileId(1), mid_src, &mut interner);
    let root_p = parse_module(FileId(2), root_src, &mut interner);
    assert!(leaf_p.errors.is_empty(), "{:?}", leaf_p.errors);
    assert!(mid_p.errors.is_empty());
    assert!(root_p.errors.is_empty());

    let scanned = scan_unit_direct_capabilities(&leaf_p.arena, &leaf_p.top_decls, &interner);
    for expected in [
        Capability::Foreign("c".to_owned()),
        Capability::Store("postgres".to_owned()),
        Capability::Port("Socket".to_owned()),
        Capability::Named("stdio".to_owned()),
        Capability::Port("Files".to_owned()),
        Capability::Port("Clock".to_owned()),
        Capability::Port("Random".to_owned()),
        Capability::Port("Socket".to_owned()),
        Capability::Port("Process".to_owned()),
        Capability::Named("env".to_owned()),
        Capability::Port("MainArgs".to_owned()),
    ] {
        assert!(
            scanned.iter().any(|(_, u)| u.capability == expected),
            "missing scanned capability {expected:?}"
        );
    }

    let mut graph = UnitGraph::new();
    let leaf_id = graph.add_unit(vec![interner.intern("leaf")]);
    let mid_id = graph.add_unit(vec![interner.intern("mid")]);
    let root_id = graph.add_unit(vec![interner.intern("root")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: leaf_id,
                arena: &leaf_p.arena,
                top_decls: &leaf_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: mid_id,
                arena: &mid_p.arena,
                top_decls: &mid_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: root_id,
                arena: &root_p.arena,
                top_decls: &root_p.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    let root_m = parse_manifest(FileId(3), "grants = \"leaf: clock, foreign(c);\";\n").unwrap();
    let mid_denying = parse_manifest(FileId(4), "version = \"0.1.0\";\n").unwrap();
    let mid_allowing =
        parse_manifest(FileId(5), "grants = \"leaf: clock, foreign(c);\";\n").unwrap();

    let leaf_path = vec!["leaf".to_owned()];
    let mid_path = vec!["mid".to_owned()];
    let root_path = vec!["root".to_owned()];

    let inputs_no_mid = [
        UnitGrantInput {
            unit: leaf_id,
            path: &leaf_path,
            arena: &leaf_p.arena,
            top_decls: &leaf_p.top_decls,
            package_id: 2,
            own_manifest: None,
            is_dependency: true,
            is_prelude: false,
        },
        UnitGrantInput {
            unit: mid_id,
            path: &mid_path,
            arena: &mid_p.arena,
            top_decls: &mid_p.top_decls,
            package_id: 1,
            own_manifest: Some(&mid_denying),
            is_dependency: true,
            is_prelude: false,
        },
        UnitGrantInput {
            unit: root_id,
            path: &root_path,
            arena: &root_p.arena,
            top_decls: &root_p.top_decls,
            package_id: 0,
            own_manifest: None,
            is_dependency: false,
            is_prelude: false,
        },
    ];
    let v_none = check_package_grants(
        root_id,
        None,
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &inputs_no_mid,
        &interner,
    );
    assert_eq!(v_none.len(), 2, "violations: {v_none:?}");
    assert_eq!(
        v_none[0].call_chain,
        vec![
            "main".to_owned(),
            "mid.call_leaf".to_owned(),
            "leaf.get_ts".to_owned()
        ]
    );

    let v_mid_deny = check_package_grants(
        root_id,
        Some(&root_m),
        GrantPolicy::DependenciesOnly,
        &graph,
        &ws,
        &inputs_no_mid,
        &interner,
    );
    assert_eq!(v_mid_deny.len(), 2);
    assert!(
        v_mid_deny
            .iter()
            .all(|v| v.denying_package.as_deref() == Some("mid"))
    );

    let mut inputs_ok = inputs_no_mid;
    inputs_ok[1].own_manifest = Some(&mid_allowing);
    let v_ok = check_package_grants(
        root_id,
        Some(&root_m),
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &inputs_ok,
        &interner,
    );
    assert!(v_ok.is_empty(), "expected 0 violations, got {v_ok:?}");

    // Dependency unit marked `is_prelude` is STILL checked (cannot bypass grants via prelude);
    // root-package prelude unit (`is_dependency: false`) is exempt under `AllNonPrelude`.
    let mut inputs_dep_prel = inputs_no_mid;
    inputs_dep_prel[0].is_prelude = true;
    let v_dep_prel = check_package_grants(
        root_id,
        None,
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &inputs_dep_prel,
        &interner,
    );
    assert!(
        !v_dep_prel.is_empty(),
        "dependency unit imported by prelude must not bypass grants"
    );

    let mut inputs_prelude = inputs_no_mid;
    inputs_prelude[0].is_prelude = true;
    inputs_prelude[0].is_dependency = false;
    let v_prel = check_package_grants(
        root_id,
        None,
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &inputs_prelude,
        &interner,
    );
    assert!(v_prel.is_empty());

    // Cover library roots (no `main`), unit-level fallback caps (`@requires`, `Decl::Push`),
    // `Stmt::Decl`, `Expr::MethodCall`/`Unary`/`Tuple`/`InfixCall`, and `Overload`/`Ufcs` callees.
    let mut i2 = StringInterner::new();
    let lib_src = r#"
@capability("fs");
m.socket <- 1;
top_ts = now();
struct Box { v: int }
Box.ping() -> int = now();
ov(x: int) -> int = now();
ov(x: f64) -> int = 1;
@checked(1)
pub_api(b: Box) -> int {
    @capability("env")
    nested() -> int = -1;
    m2 = match b.v { n where n > 0 -> n, _ -> 0 };
    t = (b.ping(), ov(1), 1 ~ov~ 2, nested(), b::size, m2, top_ts);
    return t;
}
"#;
    let lp = parse_module(FileId(0), lib_src, &mut i2);
    assert!(lp.errors.is_empty(), "{:?}", lp.errors);
    let mut lg = UnitGraph::new();
    let u_lib = lg.add_unit(vec![i2.intern("mylib")]);
    let prel2 = PreludeConfig::standard(&mut i2);
    let lws = resolve_workspace(
        &mut lg,
        &[WorkspaceUnitInput {
            unit: u_lib,
            arena: &lp.arena,
            top_decls: &lp.top_decls,
        }],
        &i2,
        &prel2,
    );
    let lib_path = vec!["mylib".to_owned()];
    let lib_input = [UnitGrantInput {
        unit: u_lib,
        path: &lib_path,
        arena: &lp.arena,
        top_decls: &lp.top_decls,
        package_id: 0,
        own_manifest: None,
        is_dependency: false,
        is_prelude: false,
    }];
    let lv = check_package_grants(
        u_lib,
        None,
        GrantPolicy::AllNonPrelude,
        &lg,
        &lws,
        &lib_input,
        &i2,
    );
    assert!(
        lv.iter()
            .any(|v| v.capability == Capability::Named("fs".to_owned()))
    );
    assert!(
        lv.iter()
            .any(|v| v.capability == Capability::Port("Socket".to_owned()))
    );
    assert!(
        lv.iter()
            .any(|v| v.capability == Capability::Port("Clock".to_owned()))
    );
    assert!(
        lv.iter()
            .any(|v| v.capability == Capability::Named("env".to_owned()))
    );
    let lib_m = parse_manifest(FileId(9), "grants = \"mylib: fs, net, clock, env;\";\n").unwrap();
    let lv_ok = check_package_grants(
        u_lib,
        Some(&lib_m),
        GrantPolicy::AllNonPrelude,
        &lg,
        &lws,
        &lib_input,
        &i2,
    );
    assert!(lv_ok.is_empty(), "expected 0 violations, got {lv_ok:?}");

    // Exercise direct manifest_parse edge cases (`unescape_zed_string`, `parse_dotted_name`, `Capability::parse`).
    assert!(zed_resolve::unescape_zed_string("no_quotes").is_err());
    assert!(zed_resolve::unescape_zed_string("\"trailing\\\"").is_err());
    assert!(zed_resolve::parse_dotted_name("").is_err());
    assert!(Capability::parse("").is_err());
}
