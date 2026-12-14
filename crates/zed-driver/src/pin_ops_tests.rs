//! Unit tests covering edge and error-propagation paths in [`super`].

use super::*;
use crate::pin_ops_diamond::verify_hash_scoped_lockfile_entries;
use crate::pin_workflow::{check_missing_strict_entries, record_missing_lockfile_pins};
use crate::workspace_diags::{pin_mismatch_to_doc, pin_parse_error_to_doc};
use zed_hash::{Domain, Hasher};
use zed_span::SourceMap;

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
