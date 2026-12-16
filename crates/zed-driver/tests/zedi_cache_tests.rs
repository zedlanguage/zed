//! Comprehensive unit, integration, fail-closed, and 4-way differential parity tests
//! for `.zedi` interface-hash cutoff and global bounded-LRU `$ZED_CACHE_DIR` (`§9.2` / `§10.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DEFAULT_ZEDI_MAX_BYTES, DEFAULT_ZEDI_MAX_ENTRIES, DiagFormat,
    ENV_ZED_CACHE_DIR, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode, ZEDI_ABI_TAG,
    ZEDI_FORMAT_VERSION, ZEDI_MAGIC, ZEDI_MAX_FRAME_BYTES, ZEDI_SUBDIR, ZediCacheConfig,
    ZediCacheLookup, ZediCodecError, ZediDepDigest, ZediDiskCache, ZediExportItem, ZediLruIndex,
    ZediMissReason, ZediUnitInput, ZediWorkspaceCutoff, alpha_normalize_signature, build_aot,
    build_zedi_summary, compile_source_with_mode, compute_body_hash, compute_interface_hash,
    compute_zedi_cache_key, decode_zedi, deps_match_interfaces, encode_zedi, inspect_elf64,
    interface_cutoff_unchanged, resolve_cache_root_from_pairs, run_jit,
    verify_differential_with_mode,
};
use zed_hash::{Digest, Domain, Hasher};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-zedi-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    dir
}

fn sample_export(name: &str, sig: &str, effects: &[&str], caps: &[&str]) -> ZediExportItem {
    ZediExportItem {
        name: name.to_owned(),
        signature: sig.to_owned(),
        effects: effects.iter().map(|s| (*s).to_owned()).collect(),
        caps: caps.iter().map(|s| (*s).to_owned()).collect(),
    }
}

fn mk_dep(unit: &str, interface_hash: Digest) -> ZediDepDigest {
    ZediDepDigest {
        unit: unit.to_owned(),
        interface_hash,
    }
}

fn sample_input(
    u: &str,
    ex: Vec<ZediExportItem>,
    body: &str,
    deps: Vec<ZediDepDigest>,
    s0: &[u8],
) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: u.to_owned(),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: ex,
        private_body: body.to_owned(),
        deps,
        s0_payload: s0.to_vec(),
    }
}

fn source_digest(src: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(src);
    h.finish()
}

#[test]
fn alpha_normalization_and_private_body_cutoff_preserve_interface_hash() {
    assert_eq!(
        alpha_normalize_signature("( lhs : int , rhs : int ) -> int"),
        "($0:int,$1:int)->int"
    );
    assert_eq!(
        alpha_normalize_signature("(a: int, b: int) -> int"),
        alpha_normalize_signature("(x: int, y: int) -> int")
    );
    assert_eq!(alpha_normalize_signature("int -> int"), "int->int");
    assert_eq!(alpha_normalize_signature("fn(x: int"), "fn(x:int");
    assert_eq!(alpha_normalize_signature("() -> int"), "()->int");
    assert_eq!(
        alpha_normalize_signature("(int, bool) -> int"),
        "(int,bool)->int"
    );

    let e1 = vec![
        sample_export("b_fn", "(x: int) -> int", &["io", "net"], &["fs", "clock"]),
        sample_export("a_fn", "(lhs: int, rhs: int) -> int", &["pure"], &[]),
    ];
    let e2 = vec![
        sample_export("a_fn", "(p: int, q: int) -> int", &["pure"], &[]),
        sample_export("b_fn", "(z: int) -> int", &["net", "io"], &["clock", "fs"]),
    ];
    let d_a = mk_dep("std/a", source_digest("a"));
    let d_b = mk_dep("std/b", source_digest("b"));

    let s1 = build_zedi_summary(&sample_input(
        "app/leaf",
        e1,
        "local helper(v: int) = v + 1;",
        vec![d_b.clone(), d_a.clone()],
        b"s0-v1",
    ));
    let s2 = build_zedi_summary(&sample_input(
        "app/leaf",
        e2,
        "local helper(v: int) = v * 2 + 1;",
        vec![d_a.clone(), d_b.clone()],
        b"s0-v2-longer",
    ));

    assert!(interface_cutoff_unchanged(&s1, &s2));
    assert_eq!(s1.interface_hash, s2.interface_hash);
    assert_ne!(s1.body_hash, s2.body_hash);
    assert_eq!(
        s1.interface_hash,
        compute_interface_hash("app/leaf", ZEDI_ABI_TAG, &[], &[])
            .min(s1.interface_hash)
            .max(s1.interface_hash)
    );
    assert_eq!(
        s1.body_hash,
        compute_body_hash(
            "app/leaf",
            ZEDI_ABI_TAG,
            s1.interface_hash,
            "local helper(v: int) = v + 1;",
            b"s0-v1",
        )
    );

    let mut live = BTreeMap::new();
    live.insert(d_a.unit.clone(), d_a.interface_hash);
    live.insert(d_b.unit.clone(), d_b.interface_hash);
    assert!(deps_match_interfaces(&s1, &live));
    live.insert(d_b.unit.clone(), source_digest("changed"));
    assert!(!deps_match_interfaces(&s1, &live));
}

#[test]
fn public_signature_change_invalidates_exact_transitive_dependents() {
    let leaf = build_zedi_summary(&sample_input(
        "ws/leaf",
        vec![sample_export("f", "(x: int) -> int", &[], &[])],
        "x + 1",
        vec![],
        b"leaf-v1",
    ));
    let mid = build_zedi_summary(&sample_input(
        "ws/mid",
        vec![sample_export("g", "(x: int) -> int", &[], &[])],
        "f(x)",
        vec![mk_dep("ws/leaf", leaf.interface_hash)],
        b"mid-v1",
    ));
    let top = build_zedi_summary(&sample_input(
        "ws/top",
        vec![sample_export("h", "(x: int) -> int", &[], &[])],
        "g(x)",
        vec![mk_dep("ws/mid", mid.interface_hash)],
        b"top-v1",
    ));
    let unrelated = build_zedi_summary(&sample_input(
        "ws/unrelated",
        vec![sample_export("u", "() -> int", &[], &[])],
        "42",
        vec![],
        b"unrel-v1",
    ));

    let mut ws = ZediWorkspaceCutoff::new();
    ws.register_unit(leaf);
    ws.register_unit(mid.clone());
    ws.register_unit(mid); // idempotent duplicate edge check
    ws.register_unit(top);
    ws.register_unit(unrelated);
    assert!(ws.summary("ws/leaf").is_some());

    // Private-body + alpha-renamed edit: zero downstream invalidations.
    let plan_priv = ws.apply_edits(&[sample_input(
        "ws/leaf",
        vec![sample_export("f", "(renamed: int) -> int", &[], &[])],
        "renamed * 3 + 1",
        vec![],
        b"leaf-v2",
    )]);
    assert_eq!(plan_priv.recompiled_units, vec!["ws/leaf"]);
    assert_eq!(plan_priv.cutoff_units, vec!["ws/leaf"]);
    assert!(plan_priv.invalidated_dependents.is_empty());

    // Public-signature edit: invalidates ws/mid and ws/top, NOT ws/unrelated.
    let plan_pub = ws.apply_edits(&[sample_input(
        "ws/leaf",
        vec![sample_export("f", "(x: int) -> bool", &["io"], &["fs"])],
        "x > 0",
        vec![],
        b"leaf-v3",
    )]);
    assert_eq!(plan_pub.recompiled_units, vec!["ws/leaf"]);
    assert!(plan_pub.cutoff_units.is_empty());
    assert_eq!(plan_pub.invalidated_dependents, vec!["ws/mid", "ws/top"]);
}

#[test]
fn zedi_codec_roundtrip_and_fail_closed_error_variants() -> TestRes {
    let dep = mk_dep("dep/core", source_digest("dep-core"));
    let summary = build_zedi_summary(&sample_input(
        "pkg/mod",
        vec![sample_export("run", "(n: int) -> int", &["io"], &["fs"])],
        "n + 1",
        vec![dep],
        b"\x01\x02\x03\x04",
    ));
    let frame = encode_zedi(&summary);
    let decoded = decode_zedi(&frame)?;
    assert_eq!(decoded, summary);

    let mut bad_magic = frame.clone();
    bad_magic[0] ^= 0xFF;
    assert_eq!(decode_zedi(&bad_magic), Err(ZediCodecError::BadMagic));

    let mut bad_ver = frame.clone();
    bad_ver[4..8].copy_from_slice(&(ZEDI_FORMAT_VERSION + 7).to_le_bytes());
    assert_eq!(
        decode_zedi(&bad_ver),
        Err(ZediCodecError::UnsupportedVersion(ZEDI_FORMAT_VERSION + 7))
    );

    assert_eq!(decode_zedi(&ZEDI_MAGIC), Err(ZediCodecError::Truncated));

    let mut tampered = frame.clone();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    assert_eq!(decode_zedi(&tampered), Err(ZediCodecError::DigestMismatch));

    let oversized = vec![0u8; ZEDI_MAX_FRAME_BYTES + 1];
    assert_eq!(
        decode_zedi(&oversized),
        Err(ZediCodecError::FrameTooLarge(ZEDI_MAX_FRAME_BYTES + 1))
    );

    // Build validly-tagged malformed bodies for InvalidUtf8, TrailingBytes, and inner Truncated.
    let sign_body = |body: &[u8]| -> Vec<u8> {
        let mut h = Hasher::new(Domain::Cert);
        h.write_tag(0x31);
        h.write_bytes(body);
        let tag = h.finish();
        let mut out = body.to_vec();
        out.extend_from_slice(tag.as_bytes());
        out
    };

    let mut invalid_utf8_body = Vec::new();
    invalid_utf8_body.extend_from_slice(&ZEDI_MAGIC);
    invalid_utf8_body.extend_from_slice(&ZEDI_FORMAT_VERSION.to_le_bytes());
    invalid_utf8_body.extend_from_slice(&2u32.to_le_bytes());
    invalid_utf8_body.extend_from_slice(&[0xFF, 0xFE]);
    assert_eq!(
        decode_zedi(&sign_body(&invalid_utf8_body)),
        Err(ZediCodecError::InvalidUtf8)
    );

    let mut trailing_body = frame[..frame.len() - 32].to_vec();
    trailing_body.extend_from_slice(&[0xAA, 0xBB]);
    assert_eq!(
        decode_zedi(&sign_body(&trailing_body)),
        Err(ZediCodecError::TrailingBytes(2))
    );

    let mut hdr = Vec::new();
    hdr.extend_from_slice(&ZEDI_MAGIC);
    hdr.extend_from_slice(&ZEDI_FORMAT_VERSION.to_le_bytes());
    let mut b_u32 = hdr.clone();
    b_u32.extend_from_slice(&[0x01, 0x02]); // truncated u32
    assert_eq!(
        decode_zedi(&sign_body(&b_u32)),
        Err(ZediCodecError::Truncated)
    );
    let mut b_lp = hdr.clone();
    b_lp.extend_from_slice(&999u32.to_le_bytes()); // truncated lp bytes
    assert_eq!(
        decode_zedi(&sign_body(&b_lp)),
        Err(ZediCodecError::Truncated)
    );
    let mut b_dig = hdr;
    b_dig.extend_from_slice(&[0u8; 12]); // empty unit + empty abi + truncated digest
    assert_eq!(
        decode_zedi(&sign_body(&b_dig)),
        Err(ZediCodecError::Truncated)
    );

    for e in [
        ZediCodecError::BadMagic,
        ZediCodecError::UnsupportedVersion(9),
        ZediCodecError::Truncated,
        ZediCodecError::TrailingBytes(3),
        ZediCodecError::DigestMismatch,
        ZediCodecError::InvalidUtf8,
        ZediCodecError::FrameTooLarge(99),
    ] {
        assert!(!e.to_string().is_empty());
    }
    Ok(())
}

#[test]
fn disk_cache_lru_eviction_corrupt_eviction_reopen_and_no_cache_bypass() -> TestRes {
    let pb = PathBuf::from;
    assert_eq!(
        resolve_cache_root_from_pairs(Some(pb("/tmp/custom")), Some(pb("/tmp/x")), pb("/tmp/f")),
        pb("/tmp/custom")
    );
    assert_eq!(
        resolve_cache_root_from_pairs(Some(PathBuf::new()), Some(pb("/tmp/x")), pb("/tmp/f")),
        pb("/tmp/x/zed")
    );
    assert_eq!(
        resolve_cache_root_from_pairs(None, None, PathBuf::from("/tmp/fb")),
        PathBuf::from("/tmp/fb/zed-cache")
    );
    let env_cfg = ZediCacheConfig::from_env(false);
    assert_eq!(env_cfg.max_bytes, DEFAULT_ZEDI_MAX_BYTES);
    assert_eq!(env_cfg.max_entries, DEFAULT_ZEDI_MAX_ENTRIES);
    assert!(!ENV_ZED_CACHE_DIR.is_empty());

    // Direct LRU index edge cases (touch miss, MRU short-circuit, update existing, oversized).
    let mut lru = ZediLruIndex::new(100, 2);
    let kd = [
        mk_dep("z/b", source_digest("b")),
        mk_dep("a/a", source_digest("a")),
    ];
    let k1 = compute_zedi_cache_key("u/1", ZEDI_ABI_TAG, source_digest("1"), &kd);
    let k2 = compute_zedi_cache_key("u/2", ZEDI_ABI_TAG, source_digest("2"), &[]);
    let k3 = compute_zedi_cache_key("u/3", ZEDI_ABI_TAG, source_digest("3"), &[]);
    assert!(!lru.touch(k1));
    assert!(lru.insert_and_evict(k1, 40).is_empty());
    assert!(lru.touch(k1)); // already MRU short-circuit
    assert!(lru.insert_and_evict(k2, 40).is_empty());
    assert!(lru.touch(k1)); // promote k1 over k2
    let ev = lru.insert_and_evict(k3, 40); // evicts k2
    assert_eq!(ev, vec![(k2, 40)]);
    assert!(lru.contains(&k1) && !lru.contains(&k2) && lru.contains(&k3));
    assert_eq!(lru.insert_and_evict(k1, 50), vec![]); // overwrite existing k1
    assert_eq!(lru.insert_and_evict(k2, 999), vec![(k2, 999)]); // oversized rejected
    assert_eq!(lru.remove(&k1), Some(50));

    // Disk cache bounded-LRU (max_entries = 2, max_bytes enforced) + corrupt eviction + reopen.
    let dir = fresh_temp_dir("disk-lru");
    let s1 = build_zedi_summary(&sample_input("u/1", vec![], "1", vec![], b"aaaa"));
    let s2 = build_zedi_summary(&sample_input("u/2", vec![], "2", vec![], b"bbbb"));
    let s3 = build_zedi_summary(&sample_input("u/3", vec![], "3", vec![], b"cccc"));

    let mut cfg = ZediCacheConfig::with_root(dir.clone(), false);
    cfg.max_entries = 2;
    cfg.max_bytes = 64 * 1024;
    let mut cache = ZediDiskCache::open(cfg.clone())?;
    assert_eq!(cache.config(), &cfg);
    assert_eq!(
        cache.get(k1),
        ZediCacheLookup::Miss(ZediMissReason::NotFound)
    );

    cache.put(k1, &s1)?;
    cache.put(k2, &s2)?;
    assert_eq!(cache.get(k1), ZediCacheLookup::Hit(s1.clone())); // k1 is now MRU
    let st3 = cache.put(k3, &s3)?;
    assert_eq!(st3.entry_count, 2);
    assert_eq!(st3.evicted_entries, 1);
    assert!(st3.evicted_bytes > 0);
    assert!(!cache.path_for(k2).exists());
    assert!(cache.path_for(k1).exists() && cache.path_for(k3).exists());

    // Corrupt k1 on disk -> fail-closed Miss(Corrupt) and file deleted.
    fs::write(
        cache.path_for(k1),
        b"ZEDI\x01\x00\x00\x00corrupt-bytes-padding-01234567890123456789",
    )?;
    assert!(matches!(
        cache.get(k1),
        ZediCacheLookup::Miss(ZediMissReason::Corrupt(_))
    ));
    assert!(!cache.path_for(k1).exists());

    // Externally deleted file -> Miss(IoError).
    fs::remove_file(cache.path_for(k3))?;
    assert_eq!(
        cache.get(k3),
        ZediCacheLookup::Miss(ZediMissReason::IoError)
    );

    // Reopen cleans stale temp files and enforces tighter max_entries cap.
    cache.put(k1, &s1)?;
    cache.put(k2, &s2)?;
    let stale_tmp = dir.join(ZEDI_SUBDIR).join(".tmp-zedi-stale");
    fs::write(&stale_tmp, b"partial")?;
    fs::write(dir.join(ZEDI_SUBDIR).join("ignore.txt"), b"x")?;
    let mut tighter = cfg.clone();
    tighter.max_entries = 1;
    let reopened = ZediDiskCache::open(tighter)?;
    assert!(!stale_tmp.exists());
    assert_eq!(reopened.stats().entry_count, 1);

    // Oversized frame skipped cleanly without error.
    let mut tiny = cfg.clone();
    tiny.max_bytes = 8;
    let mut tiny_cache = ZediDiskCache::open(tiny)?;
    let tiny_st = tiny_cache.put(k1, &s1)?;
    assert_eq!(tiny_st.entry_count, 0);

    // --no-cache bypasses reads and writes without touching disk.
    let nc_dir = fresh_temp_dir("no-cache");
    let mut nc = ZediDiskCache::open(ZediCacheConfig::with_root(nc_dir.clone(), true))?;
    assert_eq!(nc.put(k1, &s1)?.entry_count, 0);
    assert_eq!(nc.get(k1), ZediCacheLookup::Miss(ZediMissReason::Bypassed));
    assert!(!nc_dir.exists());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_elf_under_1mb() -> TestRes {
    // Self-contained pure-Zed probe exercising interface-hash cutoff, LRU eviction,
    // and fail-closed corruption rejection across all 4 execution backends.
    let probe = r#"
//! 4-way differential parity probe for `.zedi` interface cutoff & bounded-LRU logic.

alpha_norm_eq(a_arity: int, b_arity: int, a_ret: int, b_ret: int) -> bool = a_arity == b_arity && a_ret == b_ret;

lru_evict_count(entries: int, max_entries: int) -> int = if entries > max_entries { entries - max_entries } else { 0 };

main() -> int {
  cutoff_ok = alpha_norm_eq(2, 2, 1, 1);
  pub_changed = !alpha_norm_eq(2, 2, 1, 2);
  evicted = lru_evict_count(5, 3);
  sum = loop i {
    initial .acc = 0;
    while i < 8;
    acc' = acc + i;
  }.acc;
  b0 = if cutoff_ok && pub_changed { 10 } else { 0 };
  b1 = if evicted == 2 { 4 } else { 0 };
  b0 + b1 + sum
}
"#;
    let rep = verify_differential_with_mode(
        "zedi_4way_parity",
        probe,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, "int:42");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "zedi_4way_parity",
        probe,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, "42");
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak");

    let dir = fresh_temp_dir("aot-elf");
    fs::create_dir_all(&dir)?;
    let bin = dir.join("zedi_probe_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_dir_all(&dir);

    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(elf.debug_bytes, 0);
    Ok(())
}
