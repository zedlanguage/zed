//! Wave 2 coverage closure tests for `zed-resolve`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::{
    CaptureConflictKind, DefFingerprint, DefId, Namespace, PreludeConfig, PreludeDeclKind,
    PreludeInterface, ScopeEdgeKind, SymbolQueryEntry, SymbolQueryKey, UnitExportFingerprints,
    UnitGraph, UnitId, UnitSymbolQueries, WorkspaceUnitInput, build_embedded_prelude_interface,
    compute_closed_export_summaries, embedded_prelude_unit_mask, extract_unit_symbol_queries,
    is_decl_unary_callable, is_embedded_prelude_export, is_embedded_prelude_unary_func,
    resolve_unit, resolve_workspace, visit_code_ident_tokens,
};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

fn parse_unit(src: &str, interner: &mut StringInterner) -> ParseOutput {
    parse_module(FileId(1), src, interner)
}

#[test]
fn prelude_tables_and_code_ident_scanner() {
    assert!(is_embedded_prelude_export("cos"));
    assert!(!is_embedded_prelude_export("__nonexistent_symbol__"));
    assert!(is_embedded_prelude_unary_func("cos"));
    assert!(!is_embedded_prelude_unary_func("__nonexistent_symbol__"));
    let mask = embedded_prelude_unit_mask(["cos", "csv", "identity", "__missing__"]);
    assert_ne!(mask, 0);

    let mut interner = StringInterner::new();
    let parsed = parse_unit(
        concat!(
            "@pure\nu1(x: int, y: int = 1) -> int = x + y;\n",
            "u2(x: int, y: int) -> int = x + y;\nstruct S { a: int }\n"
        ),
        &mut interner,
    );
    assert!(is_decl_unary_callable(&parsed.arena, parsed.top_decls[0]));
    assert!(!is_decl_unary_callable(&parsed.arena, parsed.top_decls[1]));
    assert!(!is_decl_unary_callable(&parsed.arena, parsed.top_decls[2]));

    let sample = concat!(
        "// line comment with ignored_ident\n",
        "/* nested /* block */ comment ignored2 */ ",
        "alpha #atom_tag @ann_name ",
        "\"str \\\"esc\\\" ${interp_a + {nested_b}} tail\" ",
        "\"unclosed ${broken_nl\nstill_code ",
        "\"\"\"triple \\\"esc\\\" ${tri_c}\nline2\"\"\" ",
        "omega_1\n"
    );
    let mut idents = Vec::new();
    visit_code_ident_tokens(sample, |tok, _s, _e| idents.push(tok.to_owned()));
    assert!(idents.contains(&"alpha".to_owned()));
    assert!(idents.contains(&"interp_a".to_owned()));
    assert!(idents.contains(&"nested_b".to_owned()));
    assert!(idents.contains(&"broken_nl".to_owned()));
    assert!(idents.contains(&"tri_c".to_owned()));
    assert!(idents.contains(&"omega_1".to_owned()));
    assert!(!idents.contains(&"ignored_ident".to_owned()));
    assert!(!idents.contains(&"ignored2".to_owned()));
    assert!(!idents.contains(&"atom_tag".to_owned()));
}

#[test]
fn prelude_interface_build_codec_verify_and_queries() {
    for tag in 0u8..=8 {
        if let Some(k) = PreludeDeclKind::from_tag(tag) {
            assert_eq!(k.to_tag(), tag);
        }
    }
    assert!(PreludeDeclKind::from_tag(255).is_none());

    let iface = build_embedded_prelude_interface();
    assert_eq!(
        iface.format_version(),
        zed_resolve::PRELUDE_INTERFACE_VERSION
    );
    assert_ne!(iface.content_hash(), Digest::ZERO);
    assert!(!iface.units().is_empty());
    assert!(!iface.decls().is_empty());
    assert!(iface.unit(0).is_some());
    assert!(iface.unit(u16::MAX).is_none());
    assert!(iface.decl(0).is_some());
    assert!(iface.decl(u32::MAX).is_none());
    assert!(iface.contains_public_value("cos"));
    assert!(iface.contains_public_export("cos"));
    assert!(iface.is_unary_public_func("cos"));
    assert!(iface.contains_public_type("Ordering"));
    assert!(iface.contains_public_struct("Pair"));
    assert!(!iface.contains_public_type("__none__"));
    assert!(!iface.contains_public_struct("__none__"));
    assert!(!iface.lookup_decls("cos").is_empty());
    assert!(iface.lookup_decls("__none__").is_empty());

    let mut interner = StringInterner::new();
    let cfg = iface.to_prelude_config(&mut interner);
    assert!(!cfg.funcs.is_empty());
    let mut trans = Vec::new();
    iface.collect_transitive_decls(["cos", "identity", "__missing__"], &mut trans);
    assert!(!trans.is_empty());

    let bytes = iface.encode_binary();
    let decoded = PreludeInterface::decode_binary(&bytes).expect("ok");
    assert_eq!(decoded.content_hash(), iface.content_hash());
    decoded.verify_against_embedded().expect("ok");

    assert!(PreludeInterface::decode_binary(b"SHORT").is_err());
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xFF;
    assert!(PreludeInterface::decode_binary(&bad_magic).is_err());
    let mut bad_ver = bytes.clone();
    bad_ver[8] ^= 0xFF;
    assert!(PreludeInterface::decode_binary(&bad_ver).is_err());
    let mut bad_digest = bytes.clone();
    if let Some(last) = bad_digest.last_mut() {
        *last ^= 0x55;
    }
    assert!(PreludeInterface::decode_binary(&bad_digest).is_err());
}

#[test]
fn prelude_interface_custom_verify_edges() {
    let src_a = "type T = int;\nconst_v = 1;\nfoo(x: T) -> T = x + const_v;\nstruct Box { v: T }\n";
    let src_b = "bar(x: int) -> int = foo(x);\n";
    let custom = PreludeInterface::from_units(
        &[(&["u", "a"], "a.zed", src_a), (&["u", "b"], "b.zed", src_b)],
        100,
    );
    custom
        .verify_against_sources(&[(&["u", "a"], "a.zed", src_a), (&["u", "b"], "b.zed", src_b)])
        .expect("ok");
    assert!(custom.verify_against_sources(&[]).is_err());
    assert!(
        custom
            .verify_against_sources(&[
                (&["u", "a"], "a.zed", "foo(x: int) -> int = x + 2;\n"),
                (&["u", "b"], "b.zed", src_b),
            ])
            .is_err()
    );
    assert!(
        custom
            .verify_against_sources(&[
                (&["u", "wrong"], "a.zed", src_a),
                (&["u", "b"], "b.zed", src_b),
            ])
            .is_err()
    );
}

#[test]
fn export_hash_symbol_fingerprints_and_queries() {
    let mut interner = StringInterner::new();
    let src1 = "type Alias = int;\nf(x: Alias) -> int = x + 1;\nstruct S { a: int }\n";
    let src2 = "import lib { f, S };\nstruct Wrap { inner: S }\ng(x: int) -> int = f(x);\n";
    let p1 = parse_unit(src1, &mut interner);
    let p2 = parse_unit(src2, &mut interner);

    let fp1 = UnitExportFingerprints::from_ast(&p1.arena, &p1.top_decls, &interner);
    let fp2 = UnitExportFingerprints::from_ast(&p2.arena, &p2.top_decls, &interner);
    assert!(!fp1.is_empty());
    assert!(fp1.len() >= 3);
    assert_eq!(fp1.iter().count(), fp1.len());
    assert!(!fp1.fingerprint("f", Namespace::Value).is_absent());
    assert!(fp1.fingerprint("missing", Namespace::Value).is_absent());
    assert!(DefFingerprint::absent().is_absent());

    assert_eq!(fp1.with_dependency_salt(Digest::ZERO).len(), fp1.len());
    let salted = fp1.with_dependency_salt(Digest::from_bytes([7u8; 32]));
    assert_ne!(
        salted.fingerprint("f", Namespace::Value),
        fp1.fingerprint("f", Namespace::Value)
    );
    assert!(!fp1.diff_changed(&fp2).is_empty());
    assert!(!fp2.diff_changed(&fp1).is_empty());

    let lib_sym = interner.intern("lib");
    let app_sym = interner.intern("app");
    let mut graph = UnitGraph::new();
    let u_lib = graph.add_unit(vec![lib_sym]);
    let u_app = graph.add_unit(vec![app_sym]);
    let prelude = PreludeConfig::default();
    let _ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: u_lib,
                arena: &p1.arena,
                top_decls: &p1.top_decls,
            },
            WorkspaceUnitInput {
                unit: u_app,
                arena: &p2.arena,
                top_decls: &p2.top_decls,
            },
        ],
        &interner,
        &prelude,
    );
    let res2 = resolve_unit(&p2.arena, &p2.top_decls, &interner, &prelude);
    let mut unit_names = std::collections::HashMap::default();
    unit_names.insert(u_lib, "lib".to_owned());
    let queries = extract_unit_symbol_queries(
        &p2.arena,
        &p2.top_decls,
        &res2,
        &interner,
        &unit_names,
        &["lib".to_owned()],
        |u| (u == "lib").then_some(&fp1),
    );
    let _ = (
        queries.digest(),
        queries.entries(),
        queries.len(),
        queries.is_empty(),
    );
}

#[test]
fn export_hash_manual_queries_and_closed_summaries() {
    let mut interner = StringInterner::new();
    let p1 = parse_unit(
        "type Alias = int;\nf(x: Alias) -> int = x + 1;\nstruct S { a: int }\n",
        &mut interner,
    );
    let p2 = parse_unit(
        "import lib { f, S };\nstruct Wrap { inner: S }\ng(x: int) -> int = f(x);\n",
        &mut interner,
    );
    let fp1 = UnitExportFingerprints::from_ast(&p1.arena, &p1.top_decls, &interner);
    let fp2 = UnitExportFingerprints::from_ast(&p2.arena, &p2.top_decls, &interner);
    let manual_q = UnitSymbolQueries::from_entries(vec![
        SymbolQueryEntry {
            key: SymbolQueryKey {
                target_unit: "u0".to_owned(),
                symbol_name: "f".to_owned(),
                namespace: Namespace::Value,
            },
            fingerprint: fp1.fingerprint("f", Namespace::Value),
        },
        SymbolQueryEntry {
            key: SymbolQueryKey {
                target_unit: "u0".to_owned(),
                symbol_name: "u".to_owned(),
                namespace: Namespace::Unit,
            },
            fingerprint: DefFingerprint::absent(),
        },
    ]);
    let by_u1 = BTreeMap::from([("u0", &fp1)]);
    let by_u2 = BTreeMap::from([("u0", &fp2)]);
    assert!(manual_q.all_unchanged(|u| by_u1.get(u).copied()));
    assert!(!manual_q.all_unchanged(|u| by_u2.get(u).copied()));
    assert_ne!(manual_q.digest(), Digest::ZERO);

    let closed = compute_closed_export_summaries(&p1.arena, &p1.top_decls, &interner);
    assert!(closed.len() >= 3);
}

#[test]
fn numeric_types_specs_gens_dot_and_scope_graph_view() {
    let mut interner = StringInterner::new();
    let src_lib = "helper(x: i7, y: f8e4m3fn) -> u128 = 0;\n";
    let src_main = concat!(
        "import lib as L;\n",
        "interface Monoid<T> {\n",
        "  combine(a: T, b: T) -> T;\n",
        "  law assoc(x: T, y: T, z: T) = combine(combine(x, y), z) == combine(x, combine(y, z));\n",
        "}\n",
        "struct Counter { v: int }\n",
        "calc(n: i7, q: t1_58) -> int\n",
        "  requires n >= 0\n",
        "  ensures result >= 0\n",
        "= {\n",
        "  type LocalI = int;\n",
        "  @pure\n",
        "  inner(k: LocalI) -> LocalI = k + 1;\n",
        "  x: LocalI = 1;\n",
        "  (a, b) = (2, 3);\n",
        "  unused_tmp = 42;\n",
        "  total = for i in 0..3 with acc = 0 { acc' = acc + i; acc' };\n",
        "  inner(x + a + b + total)\n",
        "};\n",
    );
    let p_lib = parse_unit(src_lib, &mut interner);
    let p_main = parse_unit(src_main, &mut interner);
    let lib_sym = interner.intern("lib");
    let main_sym = interner.intern("main");

    let mut graph = UnitGraph::new();
    let u_lib = graph.add_unit(vec![lib_sym]);
    let u_main = graph.add_unit(vec![main_sym]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: u_lib,
                arena: &p_lib.arena,
                top_decls: &p_lib.top_decls,
            },
            WorkspaceUnitInput {
                unit: u_main,
                arena: &p_main.arena,
                top_decls: &p_main.top_decls,
            },
        ],
        &interner,
        &prelude,
    );
    let _main_res = ws.units.get(u_main).expect("ok");
    let ru = resolve_unit(&p_main.arena, &p_main.top_decls, &interner, &prelude);
    let sg = ru.scope_graph();
    assert!(sg.scope_count() >= 1);
    let root = sg.scope_at_offset(0);
    let _ = (
        sg.parent(root),
        sg.depth(root),
        sg.scope_span(root),
        sg.scope_kind(root),
    );
    let _ = sg.foreign_nodes();
    assert!(sg.foreign_node(DefId(0)).is_none());
    assert!(!sg.is_read_only_foreign(DefId(0)));
    assert!(sg.foreign_node_by_symbol("c", "calc").is_none());
    let calc_sym = interner.intern("calc");
    let _ = sg.lookup_in_scope(root, Namespace::Value, calc_sym);
    let _ = sg.visible_defs_in_scope(root, Namespace::Value);
    let _ = sg.visible_defs_in_scope(root, Namespace::Type);
    let _ = sg.unit_aliases_in_scope(root);
    let _ = UnitId(0);
}

#[test]
fn walk_spec_gen_foreign_and_scope_graph_closure() {
    let mut interner = StringInterner::new();
    let src = r#"@foreign("c", "puts")
puts(s: Utf8String) -> int;
interface Ring {
  combine(a: int, b: int) -> int;
  law refl(a: int) = a == a;
}
law top_law(a: int) = a == a proof { true };
local law local_law(a: int) = a == a proof { true };
f_nested(x: int) -> int = {
  type NestedT = int;
  interface InnerIface {
    m(v: NestedT) -> NestedT;
    law ilaw(v: NestedT) = v == v;
  }
  law inner_law(v: int) = v == v proof { true };
  gen {
    @pure
    sub(k: int) -> int = k + 1;
    t: int = x;
    (u, v) = (t, 2);
    yield sub(u + v);
  };
  x
};
"#;
    let parsed = parse_unit(src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let ru = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let sg = ru.scope_graph();
    let _ = sg.root_scope();
    let _ = sg.foreign_nodes();
    if let Some(fnode) = sg.foreign_node_by_symbol("c", "puts") {
        assert!(sg.is_read_only_foreign(fnode.def_id));
        assert!(sg.foreign_node(fnode.def_id).is_some());
    }
    let _ = ScopeEdgeKind::Parent;
    let _ = format!("{:?}", CaptureConflictKind::ReadOnlyForeignSymbol);
}
