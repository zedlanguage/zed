//! Coverage and adversarial regression tests for `zed-resolve` prelude interface,
//! scanner, tables, symbol export fingerprints, and numeric type recognition.

use zed_hash::{Domain, Hasher};
use zed_intern::StringInterner;
use zed_resolve::Namespace;
use zed_resolve::export_hash_symbol::{
    DefFingerprint, SymbolQueryEntry, SymbolQueryKey, UnitExportFingerprints, UnitSymbolQueries,
};
use zed_resolve::numeric_types::is_builtin_numeric_type_name;
use zed_resolve::prelude_interface::{
    PRELUDE_INTERFACE_VERSION, PreludeDeclKind, PreludeInterface, PreludeInterfaceError,
};
use zed_resolve::prelude_load::{EMBEDDED_PRELUDE_UNITS, load_embedded_prelude};
use zed_resolve::prelude_scan::visit_code_ident_tokens;
use zed_resolve::prelude_tables::{
    EMBEDDED_PRELUDE_UNARY_FUNCS, embedded_prelude_unit_mask, is_decl_unary_callable,
    is_embedded_prelude_export, is_embedded_prelude_unary_func,
};
use zed_span::FileId;
use zed_syntax::parser::parse_module;

#[test]
fn prelude_scan_handles_comments_strings_escapes_and_idents() {
    let src = r#"
        // line comment with fake_ident
        /* block comment /* nested */ fake_block */
        x = "string with \"escaped\" fake_str";
        y = 'a';
        z = '\n';
        foo_1 + bar2
    "#;
    let mut toks = Vec::new();
    visit_code_ident_tokens(src, |tok, s, e| {
        assert_eq!(&src[s..e], tok);
        toks.push(tok.to_owned());
    });
    assert!(toks.contains(&"x".to_owned()));
    assert!(toks.contains(&"foo_1".to_owned()));
    assert!(toks.contains(&"bar2".to_owned()));
    assert!(!toks.contains(&"fake_ident".to_owned()));
    assert!(!toks.contains(&"fake_block".to_owned()));
    assert!(!toks.contains(&"fake_str".to_owned()));
}

#[test]
fn prelude_tables_exports_unary_and_unit_mask() {
    let sample = EMBEDDED_PRELUDE_UNARY_FUNCS[0];
    assert!(is_embedded_prelude_export(sample));
    assert!(!is_embedded_prelude_export("__definitely_not_prelude__"));
    assert!(is_embedded_prelude_unary_func(sample));
    assert!(!is_embedded_prelude_unary_func(
        "__definitely_not_prelude__"
    ));

    let mask = embedded_prelude_unit_mask([sample, "__missing__"]);
    assert_ne!(mask, 0);
    assert_eq!(embedded_prelude_unit_mask(["__missing__"]), 0);

    let mut interner = StringInterner::new();
    let parsed = parse_module(
        FileId(0),
        "id(x: int) -> int = x;\nadd(a: int, b: int) -> int = a + b;\nC = 1;",
        &mut interner,
    );
    assert!(parsed.errors.is_empty());
    assert!(is_decl_unary_callable(&parsed.arena, parsed.top_decls[0]));
    assert!(!is_decl_unary_callable(&parsed.arena, parsed.top_decls[1]));
    assert!(!is_decl_unary_callable(&parsed.arena, parsed.top_decls[2]));
}

#[test]
fn prelude_interface_build_query_encode_decode_and_verify() {
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 100);
    let iface = PreludeInterface::from_loaded(&loaded, &interner);

    assert_eq!(iface.format_version(), PRELUDE_INTERFACE_VERSION);
    assert_eq!(iface.content_hash(), loaded.content_hash);
    assert_eq!(iface.units().len(), EMBEDDED_PRELUDE_UNITS.len());
    assert!(!iface.decls().is_empty());
    assert!(iface.unit(0).is_some());
    assert!(iface.unit(u16::MAX).is_none());
    assert!(iface.decl(0).is_some());
    assert!(iface.decl(u32::MAX).is_none());

    let sample = EMBEDDED_PRELUDE_UNARY_FUNCS[0];
    assert!(iface.contains_public_value(sample));
    assert!(iface.contains_public_export(sample));
    assert!(iface.is_unary_public_func(sample));
    assert!(!iface.lookup_decls(sample).is_empty());
    assert!(iface.lookup_decls("__nope__").is_empty());
    assert!(!iface.contains_public_type("__nope__"));
    assert!(!iface.contains_public_struct("__nope__"));

    // PreludeDeclKind tag round-trip
    for kind in [
        PreludeDeclKind::Value,
        PreludeDeclKind::TypeAlias,
        PreludeDeclKind::Struct,
    ] {
        assert_eq!(PreludeDeclKind::from_tag(kind.to_tag()), Some(kind));
    }
    assert_eq!(PreludeDeclKind::from_tag(255), None);

    // Binary encode/decode round-trip + verify_against_embedded
    let bytes = iface.encode_binary();
    let decoded = PreludeInterface::decode_binary(&bytes).expect("valid decode");
    assert_eq!(decoded, iface);
    decoded.verify_against_embedded().expect("embedded verify");

    // Custom from_units + verify_against_sources error branches
    let custom_specs: &[(&[&str], &str, &str)] = &[(
        &["prelude", "a"],
        "prelude.a",
        concat!(
            "struct Pair { a: int, b: int }\n",
            "type Alias = int;\n",
            "local helper(x: int) -> int = x;\n",
            "inc(x: int) -> int = helper(x) + 1;",
        ),
    )];
    let custom = PreludeInterface::from_units(custom_specs, 500);
    assert!(custom.contains_public_struct("Pair"));
    assert!(custom.contains_public_type("Alias"));
    assert!(custom.contains_public_value("inc"));
    assert!(custom.verify_against_sources(custom_specs).is_ok());

    let err_count = custom.verify_against_sources(&[]).unwrap_err();
    assert!(matches!(
        err_count,
        PreludeInterfaceError::UnitCountMismatch { .. }
    ));

    let wrong_path: &[(&[&str], &str, &str)] =
        &[(&["prelude", "b"], "prelude.b", custom_specs[0].2)];
    assert!(matches!(
        custom.verify_against_sources(wrong_path),
        Err(PreludeInterfaceError::UnitPathMismatch { .. })
    ));

    let wrong_src: &[(&[&str], &str, &str)] =
        &[(&["prelude", "a"], "prelude.a", "inc(x: int) -> int = x;")];
    assert!(matches!(
        custom.verify_against_sources(wrong_src),
        Err(PreludeInterfaceError::SourceHashMismatch { .. })
    ));

    // Codec negative checks: bad magic, bad version, truncated, integrity mismatch
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        PreludeInterface::decode_binary(&bad_magic),
        Err(PreludeInterfaceError::InvalidMagic)
    ));
    let mut bad_ver = bytes.clone();
    bad_ver[8] ^= 0x01;
    assert!(matches!(
        PreludeInterface::decode_binary(&bad_ver),
        Err(PreludeInterfaceError::IntegrityMismatch { .. }
            | PreludeInterfaceError::UnsupportedVersion { .. })
    ));
    assert!(matches!(
        PreludeInterface::decode_binary(&bytes[..4]),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));
}

#[test]
fn export_hash_symbol_fingerprints_and_queries() {
    assert!(DefFingerprint::absent().is_absent());
    let mut interner = StringInterner::new();
    let p1 = parse_module(
        FileId(0),
        "type Age = int;\nstruct Pt { x: int }\nf(x: int) -> int = x + 1;",
        &mut interner,
    );
    let p2 = parse_module(
        FileId(1),
        "type Age = int;\nstruct Pt { x: int }\nf(x: int) -> int = x + 2;\ng() -> int = 0;",
        &mut interner,
    );
    let fp1 = UnitExportFingerprints::from_ast(&p1.arena, &p1.top_decls, &interner);
    let fp2 = UnitExportFingerprints::from_ast(&p2.arena, &p2.top_decls, &interner);
    assert!(!fp1.is_empty());
    assert_eq!(fp1.len(), fp1.iter().count());
    assert!(!fp1.fingerprint("f", Namespace::Value).is_absent());
    assert!(fp1.fingerprint("missing", Namespace::Value).is_absent());

    let salted = fp1.with_dependency_salt(Hasher::hash_str(Domain::Module, "salt"));
    assert_ne!(
        fp1.fingerprint("f", Namespace::Value),
        salted.fingerprint("f", Namespace::Value)
    );
    let changed = fp1.diff_changed(&fp2);
    assert!(changed.iter().any(|(n, _)| n == "f"));
    assert!(changed.iter().any(|(n, _)| n == "g"));

    let q_ok = UnitSymbolQueries::from_entries(vec![SymbolQueryEntry {
        key: SymbolQueryKey {
            target_unit: "u".to_owned(),
            symbol_name: "Age".to_owned(),
            namespace: Namespace::Type,
        },
        fingerprint: fp1.fingerprint("Age", Namespace::Type),
    }]);
    assert!(!q_ok.is_empty());
    assert_eq!(q_ok.len(), 1);
    assert_eq!(q_ok.entries().len(), 1);
    assert!(q_ok.all_unchanged(|u| (u == "u").then_some(&fp2)));

    let q_changed = UnitSymbolQueries::from_entries(vec![SymbolQueryEntry {
        key: SymbolQueryKey {
            target_unit: "u".to_owned(),
            symbol_name: "f".to_owned(),
            namespace: Namespace::Value,
        },
        fingerprint: fp1.fingerprint("f", Namespace::Value),
    }]);
    assert!(!q_changed.all_unchanged(|u| (u == "u").then_some(&fp2)));
    assert!(!q_changed.all_unchanged(|_| None));
}

#[test]
fn numeric_types_builtin_recognition_covers_full_family() {
    for good in [
        "f4e2m1",
        "f6e2m3",
        "f6e3m2",
        "f8e4m3",
        "f8e4m3fn",
        "f8e4m3fnuz",
        "f8e5m2",
        "f8e5m2fnuz",
        "e8m0",
        "tf32",
        "bf8",
        "f128",
        "i1",
        "i8",
        "i64",
        "i128",
        "u1",
        "u8",
        "u64",
        "u128",
        "t1_58",
    ] {
        assert!(
            is_builtin_numeric_type_name(good),
            "expected builtin: {good}"
        );
    }
    let mut interner = StringInterner::new();
    let parsed = parse_module(
        FileId(0),
        "f(x: f4e2m1, y: t1_58, z: u4) -> i128 = 0;",
        &mut interner,
    );
    let res = zed_resolve::resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &zed_resolve::PreludeConfig::empty(),
    );
    assert!(
        res.errors.is_empty(),
        "unexpected resolve errors: {:?}",
        res.errors
    );
    for bad in [
        "",
        "i0",
        "i129",
        "u0",
        "u129",
        "f0",
        "f99",
        "bool",
        "Utf8String",
        "i01",
        "u08",
    ] {
        assert!(
            !is_builtin_numeric_type_name(bad),
            "expected non-builtin: {bad}"
        );
    }
}

#[test]
fn prelude_scan_covers_comments_strings_interps_and_atoms() {
    let src = concat!(
        "// line comment ignored_ident\n",
        "/* outer /* nested */ still_comment */ alpha\n",
        "\"str \\\"esc\\\" ${ inner_a + { inner_b } } tail\" beta\n",
        "\"unterminated ${ unclosed_interp\n gamma\n",
        "\"\"\"triple\n${ triple_inner }\"\"\" delta #atom_tag @annot_name 123 _under\n",
    );
    let mut found = Vec::new();
    zed_resolve::visit_code_ident_tokens(src, |tok, s, e| {
        assert_eq!(&src[s..e], tok);
        found.push(tok.to_owned());
    });
    assert_eq!(
        found,
        vec![
            "alpha",
            "inner_a",
            "inner_b",
            "beta",
            "unclosed_interp",
            "gamma",
            "triple_inner",
            "delta",
            "_under",
        ]
    );
}
