//! Unit tests for `pin_ops_diamond` covering hash-scoped entry validation,
//! lockfile parsing/emission, diamond coexistence, ambient capability conflict,
//! tampered lockfile verification, and malformed package/key rejection.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{Digest, Domain, Hasher};
use zed_resolve::{PinEntry, PinFile, PinKind};
use zed_span::{FileId, Span};

use super::{
    DepPurity, DiamondDepSpec, DiamondPinError, HashScopedPinKey, emit_canonical_diamond_pins,
    parse_and_validate_diamond_pins, resolve_diamond_pins, validate_hash_scoped_entry,
    verify_hash_scoped_lockfile_entries,
};

fn digest_of(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(tag);
    h.finish()
}

fn entry(kind: PinKind, key: &str, digest: Digest) -> PinEntry {
    PinEntry {
        kind,
        digest,
        key: key.to_owned(),
        line: 1,
        span: Span::synthetic(),
    }
}

#[test]
fn validate_parse_emit_and_resolve_diamond_pins_all_paths() {
    let d1 = digest_of("pkg-v1");
    let d2 = digest_of("pkg-v2");
    let d_other = digest_of("pkg-other");

    let k1 = HashScopedPinKey::from_package_and_digest("math.vec", d1).expect("k1");
    let k2 = HashScopedPinKey::from_package_and_digest("math.vec", d2).expect("k2");

    // 1. validate_hash_scoped_entry: unscoped, valid, malformed key, mismatched prefix.
    assert_eq!(
        validate_hash_scoped_entry(&entry(PinKind::Bytes, "math.vec", d1)).expect("unscoped"),
        None
    );
    assert_eq!(
        validate_hash_scoped_entry(&entry(PinKind::Bytes, &k1.canonical_key(), d1)).expect("valid"),
        Some(k1.clone())
    );
    assert!(validate_hash_scoped_entry(&entry(PinKind::Bytes, "math.vec@bad", d1)).is_err());
    assert!(matches!(
        validate_hash_scoped_entry(&entry(PinKind::Bytes, &k1.canonical_key(), d2)),
        Err(DiamondPinError::QualifierDigestMismatch { .. })
    ));

    // 2. parse_and_validate_diamond_pins: non-bytes + valid bytes + bad parse + bad bytes qualifier.
    let valid_text = format!(
        "unit {} app.main\nbytes {} {}\nbytes {} {}\n",
        d_other.to_hex(),
        d1.to_hex(),
        k1.canonical_key(),
        d2.to_hex(),
        k2.canonical_key()
    );
    let pf = parse_and_validate_diamond_pins(FileId(0), &valid_text).expect("valid pins");
    assert_eq!(pf.entries.len(), 3);

    assert!(matches!(
        parse_and_validate_diamond_pins(FileId(0), "not a valid pin line"),
        Err(DiamondPinError::PinParse(_))
    ));
    let bad_scoped_text = format!("bytes {} {}\n", d2.to_hex(), k1.canonical_key());
    assert!(matches!(
        parse_and_validate_diamond_pins(FileId(0), &bad_scoped_text),
        Err(DiamondPinError::QualifierDigestMismatch { .. })
    ));

    // 3. emit_canonical_diamond_pins: existing pin file, duplicate dep merging, invalid pkg name.
    let deps_diamond = vec![
        DiamondDepSpec {
            package: "math.vec".to_owned(),
            digest: d1,
            purity: DepPurity::Pure,
        },
        // Duplicate (pkg, digest) hits `and_modify(|p| p.merge(&dep.purity))`.
        DiamondDepSpec {
            package: "math.vec".to_owned(),
            digest: d1,
            purity: DepPurity::Pure,
        },
        DiamondDepSpec {
            package: "math.vec".to_owned(),
            digest: d2,
            purity: DepPurity::Pure,
        },
    ];
    let emitted = emit_canonical_diamond_pins(&deps_diamond, Some(&pf)).expect("emit");
    assert!(emitted.contains(&k1.canonical_key()));
    assert!(emitted.contains(&k2.canonical_key()));

    let bad_pkg = vec![DiamondDepSpec {
        package: "bad@pkg".to_owned(),
        digest: d1,
        purity: DepPurity::Pure,
    }];
    assert!(emit_canonical_diamond_pins(&bad_pkg, None).is_err());

    // Ambient capability diamond conflict rejected fail-closed.
    let ambient_diamond = vec![
        DiamondDepSpec {
            package: "net.http".to_owned(),
            digest: d1,
            purity: DepPurity::AmbientCapabilities {
                grants: vec!["port(Socket)".to_owned()],
                has_ffi_libraries: false,
            },
        },
        DiamondDepSpec {
            package: "net.http".to_owned(),
            digest: d2,
            purity: DepPurity::Pure,
        },
    ];
    assert!(matches!(
        emit_canonical_diamond_pins(&ambient_diamond, None),
        Err(DiamondPinError::AmbientCapabilityDiamondConflict { .. })
    ));

    // 4. resolve_diamond_pins: valid diamond, legacy unscoped fallback, mismatch, unpinned, bad pin.
    let res = resolve_diamond_pins(&pf, &deps_diamond).expect("resolve diamond");
    assert_eq!(res.resolved.len(), 2);
    assert!(res.coexisting_packages.contains_key("math.vec"));

    // Legacy unscoped fallback for single-version dep + mismatch check.
    let mut legacy_pf = PinFile::default();
    legacy_pf
        .entries
        .push(entry(PinKind::Unit, "app.main", d_other));
    legacy_pf
        .entries
        .push(entry(PinKind::Bytes, "legacy.pkg", d1));
    let single_ok = vec![DiamondDepSpec {
        package: "legacy.pkg".to_owned(),
        digest: d1,
        purity: DepPurity::Pure,
    }];
    let single_res = resolve_diamond_pins(&legacy_pf, &single_ok).expect("legacy ok");
    assert_eq!(single_res.resolved[0].matched_lockfile_key, "legacy.pkg");

    let single_mismatch = vec![DiamondDepSpec {
        package: "legacy.pkg".to_owned(),
        digest: d2,
        purity: DepPurity::Pure,
    }];
    assert!(matches!(
        resolve_diamond_pins(&legacy_pf, &single_mismatch),
        Err(DiamondPinError::DigestMismatch { .. })
    ));

    let unpinned = vec![DiamondDepSpec {
        package: "missing.pkg".to_owned(),
        digest: d1,
        purity: DepPurity::Pure,
    }];
    assert!(matches!(
        resolve_diamond_pins(&legacy_pf, &unpinned),
        Err(DiamondPinError::UnpinnedDependency { .. })
    ));

    // Bad hash-scoped pin inside `pins` triggers `?` in resolve_diamond_pins.
    let mut bad_pf = PinFile::default();
    bad_pf
        .entries
        .push(entry(PinKind::Bytes, &k1.canonical_key(), d2));
    assert!(matches!(
        resolve_diamond_pins(&bad_pf, &[]),
        Err(DiamondPinError::QualifierDigestMismatch { .. })
    ));
}

#[test]
fn verify_hash_scoped_lockfile_entries_detects_tamper_and_invalid_qualifiers() {
    let d1 = digest_of("dep-a-good");
    let d2 = digest_of("dep-a-tampered");
    let k1 = HashScopedPinKey::from_package_and_digest("dep.a", d1).expect("k1");
    let k_ok = HashScopedPinKey::from_package_and_digest("dep.ok", d1).expect("k_ok");

    let mut pf = PinFile::default();
    pf.entries.push(entry(PinKind::Unit, "u@ignored", d1));
    pf.entries.push(entry(PinKind::Bytes, "plain_pkg", d1));
    pf.entries
        .push(entry(PinKind::Bytes, &k1.canonical_key(), d1));
    pf.entries
        .push(entry(PinKind::Bytes, &k_ok.canonical_key(), d1));
    pf.entries.push(entry(PinKind::Bytes, "broken@short", d1));

    let mut dep_byte_hashes = BTreeMap::new();
    // Base package name maps to tampered digest d2 != d1 -> records tamper + mismatch.
    dep_byte_hashes.insert("dep.a".to_owned(), d2);
    // Exact hash-scoped key present -> skipped as already matched.
    dep_byte_hashes.insert(k_ok.canonical_key(), d1);

    let mut tampered = BTreeSet::new();
    let mut mismatches = Vec::new();
    let mut diags = Vec::new();
    verify_hash_scoped_lockfile_entries(
        &pf,
        &dep_byte_hashes,
        &mut tampered,
        &mut mismatches,
        &mut diags,
    );

    assert!(tampered.contains("dep.a"));
    assert_eq!(mismatches.len(), 1);
    assert_eq!(mismatches[0].key, k1.canonical_key());
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].code, "E_PIN_DIGEST");
}

#[test]
fn verify_hash_scoped_coexisting_diamond_entries_do_not_false_tamper() {
    let d1 = digest_of("dep-a-v1");
    let d2 = digest_of("dep-a-v2");
    let d_bad = digest_of("dep-a-tampered");
    let k1 = HashScopedPinKey::from_package_and_digest("dep.a", d1).expect("k1");
    let k2 = HashScopedPinKey::from_package_and_digest("dep.a", d2).expect("k2");

    let mut pf = PinFile::default();
    pf.entries
        .push(entry(PinKind::Bytes, &k1.canonical_key(), d1));
    pf.entries
        .push(entry(PinKind::Bytes, &k2.canonical_key(), d2));

    // Positive control: actual unscoped package digest matches `dep.a@h1` (one of the coexisting
    // versions) -> must NOT falsely report tamper because `dep.a@h2` has a different digest.
    let mut dep_ok = BTreeMap::new();
    dep_ok.insert("dep.a".to_owned(), d1);
    let (mut tampered, mut mismatches, mut diags) = (BTreeSet::new(), Vec::new(), Vec::new());
    verify_hash_scoped_lockfile_entries(&pf, &dep_ok, &mut tampered, &mut mismatches, &mut diags);
    assert!(tampered.is_empty(), "unexpected false tamper: {tampered:?}");
    assert!(mismatches.is_empty(), "unexpected mismatch: {mismatches:?}");
    assert!(diags.is_empty());

    // Negative control: actual digest matches NEITHER coexisting version -> reports tamper once.
    let mut dep_bad = BTreeMap::new();
    dep_bad.insert("dep.a".to_owned(), d_bad);
    verify_hash_scoped_lockfile_entries(&pf, &dep_bad, &mut tampered, &mut mismatches, &mut diags);
    assert!(tampered.contains("dep.a"));
    assert_eq!(mismatches.len(), 1);
    assert_eq!(mismatches[0].actual, d_bad);
    assert!(diags.is_empty());
}
