//! Unit tests covering edge and error-propagation paths in [`super`].

#![forbid(unsafe_code)]

use super::*;
use crate::oracle::TempDirGuard;
use zed_hash::{Domain, Hasher};

#[test]
fn covers_pin_ops_edge_helpers() {
    assert_eq!(find_hash_literal_span("import a;", 0), None);
    assert_eq!(find_hash_literal_span("import a @hash(noquote);", 0), None);
    assert_eq!(
        find_hash_literal_span("import a @hash(\"unclosed);", 0),
        None
    );
    let syn = Span::new(FileId(0), BytePos(0), BytePos(9));
    assert_eq!(inline_pin_literal_span(FileId(0), "import a;", syn), syn);
    let oob = Span::new(FileId(0), BytePos(0), BytePos(99));
    assert_eq!(inline_pin_literal_span(FileId(0), "short", oob), oob);

    let mut interner = Interner::new();
    let p = zed_syntax::parse_module(FileId(0), "import a;\n", &mut interner);
    let d = Hasher::hash_str(Domain::Module, "a");
    let hashes = BTreeMap::from([("a".to_owned(), d)]);
    for src in ["imp", "import a  "] {
        let (o, c) =
            splice_inline_hash_pins(src, &p.arena, &p.top_decls, &interner, &hashes, false);
        assert_eq!((o.as_str(), c), (src, 0));
    }

    // Repinning against malformed inline `@hash` rewrites it; missing `@` skips gracefully.
    let bad_pinned = "import a @hash(\"BAD\");\n";
    let p_bad = zed_syntax::parse_module(FileId(2), bad_pinned, &mut interner);
    let (rew_bad, cnt_bad) = splice_inline_hash_pins(
        bad_pinned,
        &p_bad.arena,
        &p_bad.top_decls,
        &interner,
        &hashes,
        true,
    );
    assert_eq!(cnt_bad, 1);
    assert!(rew_bad.contains(&d.to_hex()));

    let stale_hex = Hasher::hash_str(Domain::Module, "old").to_hex();
    let pinned_src = format!("import a @hash(\"{stale_hex}\");\n");
    let p2 = zed_syntax::parse_module(FileId(1), &pinned_src, &mut interner);
    let no_at = " ".repeat(pinned_src.len());
    let (o2, c2) =
        splice_inline_hash_pins(&no_at, &p2.arena, &p2.top_decls, &interner, &hashes, true);
    assert_eq!((o2.as_str(), c2), (no_at.as_str(), 0));

    let mut pf = PinFile::new();
    pf.upsert(PinKind::File, "data.txt".to_owned(), d);
    pf.upsert(PinKind::Unknown("proof".to_owned()), "p".to_owned(), d);
    pf.upsert(PinKind::Bytes, "unknown_dep".to_owned(), d);
    pf.upsert(PinKind::Unit, "missing_u".to_owned(), d);
    pf.upsert(PinKind::Prelude, "other.prel".to_owned(), d);
    pf.upsert(
        PinKind::Unit,
        "a".to_owned(),
        Hasher::hash_str(Domain::Module, "stale"),
    );
    let (mut tampered, mut mm) = (BTreeSet::new(), Vec::new());
    verify_pin_file_entries(&pf, &hashes, None, &BTreeMap::new(), &mut tampered, &mut mm);
    assert_eq!(mm.len(), 1);
    assert_eq!(mm[0].kind, PinKind::Unit);
    // Matching prelude entry produces no mismatch; different prelude key is skipped cleanly.
    let mut pf2 = PinFile::new();
    pf2.upsert(PinKind::Prelude, "std.p".to_owned(), d);
    pf2.upsert(PinKind::Prelude, "other.p".to_owned(), d);
    let mut mm2 = Vec::new();
    verify_pin_file_entries(
        &pf2,
        &hashes,
        Some(&("std.p".to_owned(), d)),
        &BTreeMap::new(),
        &mut tampered,
        &mut mm2,
    );
    assert!(mm2.is_empty());

    assert!(is_under_tampered_dep(
        "vendor.dep",
        &BTreeSet::from(["vendor.dep".to_owned()])
    ));
    assert!(compute_package_bytes_digest(Path::new("/nonexistent_zed_pkg_xyz")).is_err());
    assert_eq!(slash_rel_path(Path::new("/a"), Path::new("/a/x/y")), "x/y");
    let bad_deps = BTreeMap::from([("d".to_owned(), PathBuf::from("/nonexistent_zed_pkg_xyz"))]);
    // Lazy skip: when no `zed.pins` exists and `strict_verify_pins == false`, dependency
    // directories are not eagerly walked/hashed.
    assert!(
        verify_workspace_pins(
            None,
            &[],
            &bad_deps,
            &interner,
            &mut SourceMap::new(),
            false
        )
        .unwrap()
        .0
        .is_empty()
    );
    // Under `strict_verify_pins == true`, dependency byte hashing runs and propagates I/O errors.
    assert!(
        verify_workspace_pins(None, &[], &bad_deps, &interner, &mut SourceMap::new(), true)
            .is_err()
    );

    // Non-UTF-8 `zed.pins` surfaces clean `DriverError::Io` without panicking.
    let bad_utf8_dir =
        std::env::temp_dir().join(format!("zed-pin-ops-bad-utf8-{}", std::process::id()));
    let _ = fs::remove_dir_all(&bad_utf8_dir);
    assert!(fs::create_dir_all(&bad_utf8_dir).is_ok());
    assert!(fs::write(bad_utf8_dir.join("zed.pins"), [0xFFu8, 0xFEu8]).is_ok());
    assert!(
        verify_workspace_pins(
            Some(&bad_utf8_dir),
            &[],
            &BTreeMap::new(),
            &interner,
            &mut SourceMap::new(),
            false,
        )
        .is_err()
    );
    let _ = fs::remove_dir_all(&bad_utf8_dir);
}

#[test]
fn pin_ops_bytes_splicing_and_workspace_verify() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = TempDirGuard::new("pin_ops_cov")?;
    let pkg = tmp.dir.join("dep_pkg");
    fs::create_dir_all(pkg.join("sub"))?;
    fs::create_dir_all(pkg.join("empty_dir"))?;
    fs::create_dir_all(pkg.join("nested_pkg"))?;
    fs::write(pkg.join("a.zed"), "fa() -> int = 1;\n")?;
    fs::write(pkg.join("sub/b.zed"), "fb() -> int = 2;\n")?;
    fs::write(
        pkg.join("nested_pkg/zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    fs::write(pkg.join("nested_pkg/ignored.zed"), "ig() -> int = 0;\n")?;
    #[cfg(unix)]
    let _sock = {
        std::os::unix::fs::symlink("a.zed", pkg.join("sym.zed"))?;
        std::os::unix::net::UnixListener::bind(pkg.join("ignore.sock"))?
    };

    let entries = collect_package_byte_entries(&pkg)?;
    let has_entry = |rel: &str, kind: ByteEntryKind| {
        entries.iter().any(|e| e.rel_path == rel && e.kind == kind)
    };
    assert!(has_entry("a.zed", ByteEntryKind::File));
    assert!(has_entry("sub/b.zed", ByteEntryKind::File));
    #[cfg(unix)]
    assert!(has_entry("sym.zed", ByteEntryKind::Symlink));
    assert!(
        !entries
            .iter()
            .any(|e| e.rel_path.contains("nested_pkg") || e.rel_path.contains("ignore.sock"))
    );
    let dep_digest = compute_package_bytes_digest(&pkg)?;
    let ext_rel = slash_rel_path(Path::new("/pkg_a"), Path::new("/pkg_b/x.zed"));
    assert!(!ext_rel.is_empty());

    // Cover unpinned splice, unknown target skip, `repin == false` skip, and up-to-date `repin`.
    let mut interner = Interner::new();
    let d_a = Hasher::hash_str(Domain::Module, "unit_a");
    let hashes = BTreeMap::from([("a".to_owned(), d_a)]);
    let unpinned = "import a;\nimport unknown;\n";
    let p_unp = zed_syntax::parse_module(FileId(10), unpinned, &mut interner);
    let (spliced, cnt) = splice_inline_hash_pins(
        unpinned,
        &p_unp.arena,
        &p_unp.top_decls,
        &interner,
        &hashes,
        false,
    );
    assert_eq!(cnt, 1);
    assert!(spliced.contains(&d_a.to_hex()));

    let p_already = zed_syntax::parse_module(FileId(11), &spliced, &mut interner);
    for repin in [false, true] {
        let (same, c) = splice_inline_hash_pins(
            &spliced,
            &p_already.arena,
            &p_already.top_decls,
            &interner,
            &hashes,
            repin,
        );
        assert_eq!((same.as_str(), c), (spliced.as_str(), 0));
    }

    // Build `UnitPinMeta` fixtures covering prelude, tampered deps, inline digest diags/mismatches,
    // missing lockfile strict mode, lockfile syntax errors, and missing strict entries.
    let d_prel = Hasher::hash_str(Domain::Module, "std.prel");
    let d_vsub = Hasher::hash_str(Domain::Module, "vendor.sub");
    let d_main = Hasher::hash_str(Domain::Module, "main");
    let d_stale = Hasher::hash_str(Domain::Module, "stale");

    let s_prel = "p() -> int = 1;\n";
    let s_a = "fa() -> int = 2;\n";
    let s_vsub = "fv() -> int = 3;\n";
    let s_main = "import a;\nimport ghost;\nimport vendor.sub @hash(\"BAD\");\n";
    let s_inl_stale = format!("import a @hash(\"{}\");\n", d_stale.to_hex());
    let s_inl_ok = format!("import a @hash(\"{}\");\n", d_a.to_hex());

    let pp = zed_syntax::parse_module(FileId(20), s_prel, &mut interner);
    let pa = zed_syntax::parse_module(FileId(21), s_a, &mut interner);
    let pv = zed_syntax::parse_module(FileId(22), s_vsub, &mut interner);
    let pm = zed_syntax::parse_module(FileId(23), s_main, &mut interner);
    let ps = zed_syntax::parse_module(FileId(24), &s_inl_stale, &mut interner);
    let po = zed_syntax::parse_module(FileId(25), &s_inl_ok, &mut interner);

    let units = [
        UnitPinMeta {
            dotted: "std.prel",
            file_id: FileId(20),
            source: s_prel,
            arena: &pp.arena,
            top_decls: &pp.top_decls,
            export_address: d_prel,
            is_prelude: true,
        },
        UnitPinMeta {
            dotted: "a",
            file_id: FileId(21),
            source: s_a,
            arena: &pa.arena,
            top_decls: &pa.top_decls,
            export_address: d_a,
            is_prelude: false,
        },
        UnitPinMeta {
            dotted: "vendor.sub",
            file_id: FileId(22),
            source: s_vsub,
            arena: &pv.arena,
            top_decls: &pv.top_decls,
            export_address: d_vsub,
            is_prelude: false,
        },
        UnitPinMeta {
            dotted: "main",
            file_id: FileId(23),
            source: s_main,
            arena: &pm.arena,
            top_decls: &pm.top_decls,
            export_address: d_main,
            is_prelude: false,
        },
        UnitPinMeta {
            dotted: "inl_stale",
            file_id: FileId(24),
            source: &s_inl_stale,
            arena: &ps.arena,
            top_decls: &ps.top_decls,
            export_address: d_main,
            is_prelude: false,
        },
        UnitPinMeta {
            dotted: "inl_ok",
            file_id: FileId(25),
            source: &s_inl_ok,
            arena: &po.arena,
            top_decls: &po.top_decls,
            export_address: d_main,
            is_prelude: false,
        },
    ];
    let dep_roots = BTreeMap::from([("vendor".to_owned(), pkg)]);

    let root_no_pins = tmp.dir.join("root_no_pins");
    fs::create_dir_all(&root_no_pins)?;
    let (mm_lazy, diags_lazy) = verify_workspace_pins(
        Some(&root_no_pins),
        &units,
        &dep_roots,
        &interner,
        &mut SourceMap::new(),
        false,
    )?;
    assert_eq!(mm_lazy.len(), 1);
    assert!(diags_lazy.iter().any(|d| d.code == "E_PIN_DIGEST"));

    let (mm_strict_missing, diags_strict_missing) = verify_workspace_pins(
        Some(&root_no_pins),
        &units,
        &dep_roots,
        &interner,
        &mut SourceMap::new(),
        true,
    )?;
    assert!(mm_strict_missing.len() >= 4 && !diags_strict_missing.is_empty());

    let root_bad_pins = tmp.dir.join("root_bad_pins");
    fs::create_dir_all(&root_bad_pins)?;
    fs::write(root_bad_pins.join("zed.pins"), "bogus pin syntax @@@\n")?;
    let (mm_parse, diags_parse) = verify_workspace_pins(
        Some(&root_bad_pins),
        &[],
        &BTreeMap::new(),
        &interner,
        &mut SourceMap::new(),
        false,
    )?;
    assert!(mm_parse.is_empty() && !diags_parse.is_empty());

    let root_stale_pins = tmp.dir.join("root_stale_pins");
    fs::create_dir_all(&root_stale_pins)?;
    let mut pf = PinFile::new();
    assert_ne!(dep_digest, d_stale);
    pf.upsert(PinKind::Bytes, "vendor".to_owned(), d_stale);
    pf.upsert(PinKind::Unit, "vendor.sub".to_owned(), d_stale);
    pf.upsert(PinKind::Prelude, "std.prel".to_owned(), d_stale);
    pf.upsert(PinKind::Unit, "a".to_owned(), d_a);
    fs::write(root_stale_pins.join("zed.pins"), pf.format_canonical())?;

    let (mm_tampered, diags_tampered) = verify_workspace_pins(
        Some(&root_stale_pins),
        &units,
        &dep_roots,
        &interner,
        &mut SourceMap::new(),
        true,
    )?;
    assert!(
        mm_tampered
            .iter()
            .any(|m| m.kind == PinKind::Bytes && m.key == "vendor")
    );
    assert!(
        mm_tampered
            .iter()
            .any(|m| m.kind == PinKind::Prelude && m.key == "std.prel")
    );
    assert!(!mm_tampered.iter().any(|m| m.key == "vendor.sub"));
    assert!(!diags_tampered.is_empty());
    Ok(())
}
