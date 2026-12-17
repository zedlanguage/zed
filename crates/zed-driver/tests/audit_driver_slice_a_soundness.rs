//! Adversarial security, soundness, complexity, and regression suite for
//! `crates/zed-driver/src/` Slice A (`zedi_cache`, `zedi_codec`, `workspace_fs`,
//! `unit_link_map`, `value_codec_typed`, `middle_end/egraph_newton`, and
//! Slice A coverage closure).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, PackageConfig, RunConfig, ZEDI_ABI_TAG, ZEDI_EXT, ZEDI_FORMAT_VERSION,
    ZEDI_MAGIC, ZEDI_MAX_FRAME_BYTES, ZEDI_SUBDIR, ZediCacheConfig, ZediCacheLookup,
    ZediCodecError, ZediDepDigest, ZediDiskCache, ZediExportItem, ZediMissReason, ZediUnitInput,
    ZediWorkspaceCutoff, build_zedi_summary, compile_source, compile_workspace_file,
    compute_zedi_cache_key, decode_zedi, encode_zedi, link_workspace_to_source,
    load_workspace_from_file, run_jit,
};
use zed_hash::{Digest, Domain, Hasher};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct DirGuard(PathBuf);

impl DirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-slice-a-sound-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn digest_of(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_str(label);
    h.finish()
}

fn sample_input(unit: &str, body: &str, deps: Vec<ZediDepDigest>) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: unit.to_owned(),
        abi_tag: ZEDI_ABI_TAG.to_owned(),
        exports: vec![ZediExportItem {
            name: "f".to_owned(),
            signature: "(x: int) -> int".to_owned(),
            effects: vec!["pure".to_owned()],
            caps: vec![],
        }],
        private_body: body.to_owned(),
        deps,
        s0_payload: b"s0-payload".to_vec(),
    }
}

/// 1. `ZediDiskCache::put` uses `create_new(true)` exclusive temp files and leaves
///    no orphan `.tmp` artifacts behind.
#[test]
fn zedi_cache_put_roundtrip_leaves_no_orphan_tmp() -> TestRes {
    let dir = DirGuard::new("put_clean")?;
    let cfg = ZediCacheConfig::with_root(dir.path().to_path_buf(), false);
    let mut cache = ZediDiskCache::open(cfg)?;

    let input = sample_input("app.alpha", "x + 1", vec![]);
    let summary = build_zedi_summary(&input);
    let key = compute_zedi_cache_key(ZEDI_ABI_TAG, &input.unit_path, digest_of("flags"), &[]);

    cache.put(key, &summary)?;
    let hit = cache.get(key);
    assert_eq!(hit, ZediCacheLookup::Hit(summary));

    let zedi_dir = dir.path().join(ZEDI_SUBDIR);
    for entry in fs::read_dir(zedi_dir)? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        assert!(
            !name.contains(".tmp"),
            "orphan temp file left in cache dir: {name}"
        );
    }
    Ok(())
}

/// 2. `ZediDiskCache::open` skips symlinks and `ZediDiskCache::get` fails closed
///    (`Miss(IoError)`) when an indexed `<key>.zedi` is swapped for a symlink (TOCTOU).
#[cfg(unix)]
#[test]
fn zedi_cache_open_and_get_reject_symlink_escape() -> TestRes {
    use std::os::unix::fs::symlink;

    let dir = DirGuard::new("symlink_escape")?;
    let outside = dir.path().join("outside_secret.zedi");
    let cache_root = dir.path().join("cache");

    let input = sample_input("app.secret", "x + 42", vec![]);
    let summary = build_zedi_summary(&input);
    let key = compute_zedi_cache_key(ZEDI_ABI_TAG, &input.unit_path, digest_of("flags"), &[]);
    let frame = encode_zedi(&summary);
    fs::write(&outside, &frame)?;

    let cfg = ZediCacheConfig::with_root(cache_root.clone(), false);
    let mut cache = ZediDiskCache::open(cfg.clone())?;
    cache.put(key, &summary)?;

    // TOCTOU: replace the indexed regular file with a symlink pointing outside cache dir.
    let link_path = cache_root
        .join(ZEDI_SUBDIR)
        .join(format!("{}{ZEDI_EXT}", key.to_hex()));
    fs::remove_file(&link_path)?;
    symlink(&outside, &link_path)?;

    // Live `get(key)` must reject the symlink via `symlink_metadata` without reading target!
    assert_eq!(
        cache.get(key),
        ZediCacheLookup::Miss(ZediMissReason::IoError)
    );

    // Re-open must also ignore the symlink in the LRU index.
    let reopened = ZediDiskCache::open(cfg)?;
    assert_eq!(reopened.stats().entry_count, 0);
    // External target file must remain untouched.
    assert_eq!(fs::read(&outside)?, frame);
    Ok(())
}

/// 3. `ZediDiskCache::get` rejects oversized `.zedi` files (> `ZEDI_MAX_FRAME_BYTES`)
///    BEFORE reading into RAM, returns `Miss(Corrupt(FrameTooLarge(..)))`, evicts, and removes.
#[test]
fn zedi_cache_get_rejects_oversized_frame_pre_read_and_evicts() -> TestRes {
    let dir = DirGuard::new("oversized")?;
    let cfg = ZediCacheConfig::with_root(dir.path().to_path_buf(), false);
    let mut cache = ZediDiskCache::open(cfg)?;

    let input = sample_input("app.huge", "x", vec![]);
    let summary = build_zedi_summary(&input);
    let key = compute_zedi_cache_key(ZEDI_ABI_TAG, &input.unit_path, digest_of("flags"), &[]);
    cache.put(key, &summary)?;

    let huge_path = dir
        .path()
        .join(ZEDI_SUBDIR)
        .join(format!("{}{ZEDI_EXT}", key.to_hex()));

    // Sparse file of `ZEDI_MAX_FRAME_BYTES + 1` consumes 0 disk blocks on ext4/tmpfs/overlayfs.
    let f = File::create(&huge_path)?;
    f.set_len((ZEDI_MAX_FRAME_BYTES as u64) + 1)?;
    drop(f);

    let lookup = cache.get(key);
    assert_eq!(
        lookup,
        ZediCacheLookup::Miss(ZediMissReason::Corrupt(ZediCodecError::FrameTooLarge(
            ZEDI_MAX_FRAME_BYTES + 1
        )))
    );
    assert!(
        !huge_path.exists(),
        "oversized cache file should be evicted"
    );
    assert_eq!(cache.stats().entry_count, 0);
    Ok(())
}

/// 4. `ZediWorkspaceCutoff` deduplicates repeated registrations on a star graph
///    and emits sorted unique invalidation plans on export-digest change.
#[test]
fn zedi_workspace_cutoff_star_graph_deduplicates_and_sorts() {
    let mut cutoff = ZediWorkspaceCutoff::new();
    let hub = sample_input("pkg.hub", "x + 1", vec![]);
    let hub_sum = build_zedi_summary(&hub);
    let hub_iface = hub_sum.interface_hash;
    cutoff.register_unit(hub_sum);

    let dep = ZediDepDigest {
        unit: "pkg.hub".to_owned(),
        interface_hash: hub_iface,
    };
    for name in ["pkg.z_leaf", "pkg.a_leaf", "pkg.m_leaf"] {
        let leaf = sample_input(name, "x", vec![dep.clone()]);
        let leaf_sum = build_zedi_summary(&leaf);
        // Register twice to verify O(1) FxHashSet deduplication.
        cutoff.register_unit(leaf_sum.clone());
        cutoff.register_unit(leaf_sum);
    }

    // Body-only edit on hub: zero dependents invalidated (cutoff preserved).
    let hub_body_edit = sample_input("pkg.hub", "x + 2", vec![]);
    let plan_cutoff = cutoff.apply_edits(&[hub_body_edit]);
    assert!(plan_cutoff.invalidated_dependents.is_empty());

    // Signature edit on hub: all 3 leaves invalidated exactly once in sorted order.
    let mut hub_sig_edit = sample_input("pkg.hub", "x + 2", vec![]);
    hub_sig_edit.exports[0].signature = "(x: int) -> bool".to_owned();
    let plan_sig = cutoff.apply_edits(&[hub_sig_edit]);
    assert_eq!(
        plan_sig.invalidated_dependents,
        vec![
            "pkg.a_leaf".to_owned(),
            "pkg.m_leaf".to_owned(),
            "pkg.z_leaf".to_owned(),
        ]
    );
}

/// 5. `zedi_codec::decode_zedi` rejects bad magic, bad version, truncated frames,
///    trailing bytes, tampered digest, and invalid UTF-8 strings fail-closed.
#[test]
fn zedi_codec_rejects_malformed_and_adversarial_frames() {
    let input = sample_input("pkg.codec", "x + 7", vec![]);
    let summary = build_zedi_summary(&input);
    let valid = encode_zedi(&summary);

    // Bad magic.
    let mut bad_magic = valid.clone();
    bad_magic[0] ^= 0xFF;
    assert_eq!(decode_zedi(&bad_magic), Err(ZediCodecError::BadMagic));

    // Unsupported version.
    let mut bad_ver = valid.clone();
    let ver = (ZEDI_FORMAT_VERSION + 99).to_le_bytes();
    bad_ver[ZEDI_MAGIC.len()..ZEDI_MAGIC.len() + 4].copy_from_slice(&ver);
    assert_eq!(
        decode_zedi(&bad_ver),
        Err(ZediCodecError::UnsupportedVersion(ZEDI_FORMAT_VERSION + 99))
    );

    // Truncated header (< min frame size) and truncated payload with tampered tag.
    assert_eq!(decode_zedi(&valid[..4]), Err(ZediCodecError::Truncated));
    assert_eq!(
        decode_zedi(&valid[..valid.len() - 1]),
        Err(ZediCodecError::DigestMismatch)
    );

    // Trailing bytes (digest check runs over `..len-32`, so extra byte breaks digest or trailing).
    let mut trailing = valid.clone();
    trailing.push(0xAA);
    assert!(matches!(
        decode_zedi(&trailing),
        Err(ZediCodecError::TrailingBytes(_) | ZediCodecError::DigestMismatch)
    ));

    // Digest mismatch (flip last byte of integrity tag).
    let mut tampered = valid.clone();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    assert_eq!(decode_zedi(&tampered), Err(ZediCodecError::DigestMismatch));

    // Invalid UTF-8 inside unit_path with recomputed valid BLAKE3 tag so UTF-8 check fires.
    let mut bad_utf8 = valid.clone();
    let str_start = ZEDI_MAGIC.len() + 4 + 4;
    bad_utf8[str_start] = 0xFF;
    let payload_len = bad_utf8.len() - 32;
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(0x31);
    h.write_bytes(&bad_utf8[..payload_len]);
    let tag = h.finish();
    bad_utf8[payload_len..].copy_from_slice(tag.as_bytes());
    assert_eq!(decode_zedi(&bad_utf8), Err(ZediCodecError::InvalidUtf8));
}

/// 6. Multi-byte UTF-8 linking & execution without char-boundary panics.
#[test]
fn workspace_utf8_multibyte_linking_and_exec_no_panic() -> TestRes {
    let dir = DirGuard::new("utf8_link")?;
    fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.path().join("helper.zed"),
        "// π≈3.14159 🚀 café\ngreet() -> Utf8String = \"héllo 🚀 αβγ\";\nadd_one(x: int) -> int = x + 1;\n",
    )?;
    let entry = dir.path().join("main.zed");
    fs::write(
        &entry,
        "import helper.{greet, add_one};\n// résumé 日本語\nmain() -> int = add_one(41);\n",
    )?;

    let cws = compile_workspace_file(&entry, PackageConfig::default())?;
    assert!(!cws.diagnostics.has_errors(), "{:?}", cws.diagnostics);
    let ws = cws.workspace.as_ref().ok_or("missing workspace")?;
    let linked = link_workspace_to_source(ws);
    assert!(linked.contains("add_one"));
    assert!(linked.contains("héllo 🚀 αβγ"));
    Ok(())
}

/// 7. Deep diamond `Union` type DAG in `value_codec_typed::visit_type_nodes` completes
///    in linear time (`< 5s`, vs `O(2^26)` exponential hang without `FastHashSet<TypeId>`).
#[test]
fn value_codec_typed_diamond_union_dag_linear() -> TestRes {
    let mut src = String::from("type U0 = int | bool;\n");
    for i in 1..=26 {
        let prev = i - 1;
        src.push_str(&format!("type U{i} = U{prev} | U{prev};\n"));
    }
    src.push_str("main() -> U26 = 42;\n");
    let compiled = compile_source("diamond_union.zed", &src, CompileConfig::default())?;
    let out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(out.surface, "42");
    Ok(())
}

/// 8. Release middle-end pipeline (including `egraph_newton`) handles unit-returning
///    functions cleanly without indexing into empty region results.
#[test]
fn middle_end_egraph_newton_unit_fn_no_panic() -> TestRes {
    let src = r#"
noop(x: int) -> () = ();
compute(x: int) -> int = {
    let _ = noop(x);
    (x + 0) * 1
};
main() -> int = compute(21) + compute(21);
"#;
    let compiled = compile_source("egraph_unit.zed", src, CompileConfig::default())?;
    let out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(out.surface, "42");
    Ok(())
}

/// 9. `ZediDiskCache::put` propagates non-AlreadyExists I/O errors cleanly.
#[test]
fn zedi_cache_put_propagates_non_exists_io_error() -> TestRes {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir = DirGuard::new("put_io_err")?;
        let mut cache =
            ZediDiskCache::open(ZediCacheConfig::with_root(dir.path().to_path_buf(), false))?;
        let input = sample_input("pkg.ioerr", "fn f() -> int = 9;", Vec::new());
        let summary = build_zedi_summary(&input);
        let key = compute_zedi_cache_key(ZEDI_ABI_TAG, &input.unit_path, digest_of("flags"), &[]);
        let zedi_dir = dir.path().join(ZEDI_SUBDIR);
        fs::set_permissions(&zedi_dir, fs::Permissions::from_mode(0o555))?;
        let res = cache.put(key, &summary);
        let _ = fs::set_permissions(&zedi_dir, fs::Permissions::from_mode(0o755));
        assert!(res.is_err());
    }
    Ok(())
}

/// 10. `value_codec` formats payload atoms & propagates heap OOM cleanly.
#[test]
fn value_codec_formats_payload_atom_and_surface() -> TestRes {
    let mut ctx = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let mut interner = zed_intern::Interner::new();
    let name = interner.intern("some");
    let val = zed_kernel::Value::Atom {
        name,
        payload: vec![zed_kernel::Value::Int(42.into())],
    };
    let word = zed_driver::value_codec::kernel_to_word(&mut ctx, &val)?;
    let rendered =
        zed_driver::value_codec::format_word_surface(&ctx, word.as_ref(&ctx.heap)?, &interner);
    assert_eq!(rendered, "#some(42)");
    let mut oom = zed_rt::RtContext::with_limits(zed_rt::DEFAULT_STACK_LIMIT, 1);
    for v in [
        zed_kernel::Value::Str("0123456789abcdef0123456789abcdef".into()),
        zed_kernel::Value::Int(zed_num::Int::from(1u128 << 100)),
        zed_kernel::Value::Tuple(vec![
            zed_kernel::Value::Int(1.into()),
            zed_kernel::Value::Int(2.into()),
        ]),
    ] {
        assert!(zed_driver::value_codec::kernel_to_word(&mut oom, &v).is_err());
    }
    Ok(())
}

/// 11. `unit_link/interp` overloads, aliases, escapes & adjacent holes.
#[test]
fn unit_link_interp_aliases_unions_escapes_and_non_entry() -> TestRes {
    for mode in [
        zed_syntax::SyntaxMode::Legacy,
        zed_syntax::SyntaxMode::DotAssign,
    ] {
        let dir = DirGuard::new("interp_cov")?;
        fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
        fs::write(
            dir.path().join("fmt.zed"),
            concat!(
                "struct Boxed { v: int }\n",
                "type MyNever = Never;\n",
                "type NeverOr = MyNever | MyNever | Never;\n",
                "Utf8String(_t: (int, int)) -> Utf8String = \"P\";\n",
                "Utf8String(b: Boxed) -> Utf8String = \"B\";\n",
                "Utf8String(n: int) -> Utf8String = \"I\";\n",
                "Utf8String(_y: NeverOr) -> Utf8String = \"\";\n",
                "Utf8String(_x: MyNever) -> Utf8String = \"\";\n",
                "fmt_both(a: Utf8String, b: Utf8String) -> Utf8String = \"${a}\\n\\r\\t\\\\\\\"\\0\\$${b} tail\";\n",
                "fmt_cached(a: Utf8String, b: Utf8String) -> Utf8String = \"${a} ${b}\";\n",
                "fmt_mixed(a: Utf8String, n: int) -> Utf8String = \"${a}=${n}${Boxed(v: n)}${(n, 1)}!\";\n",
                "fmt_adj(a: Utf8String, n: int) -> Utf8String = \"p${a}${n}\";\n",
            ),
        )?;
        let entry = dir.path().join("main.zed");
        fs::write(
            &entry,
            concat!(
                "import fmt.{Utf8String, fmt_adj, fmt_both, fmt_cached, fmt_mixed};\n",
                "main() -> Utf8String = fmt_both(\"x\", \"y\") ++ fmt_cached(\"a\", \"b\") ++ fmt_mixed(\"k\", 7) ++ fmt_adj(\"q\", 2);\n",
            ),
        )?;
        let cfg = PackageConfig {
            syntax_mode: mode,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&entry, &cfg)?;
        assert!(!ws.has_errors(), "mode={mode:?} diags={:?}", ws.diagnostics);
        let linked = link_workspace_to_source(&ws);
        assert!(linked.contains("fmt_both") && linked.contains("\\n"));
    }
    let d2 = DirGuard::new("interp_single")?;
    fs::write(d2.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        d2.path().join("one.zed"),
        "struct B { v: int }\nUtf8String(_b: B) -> Utf8String = \"B\";\nadj(b: B) -> Utf8String = \"${b}${b}\";\n",
    )?;
    let e2 = d2.path().join("main.zed");
    fs::write(
        &e2,
        "main() -> Utf8String = { import one.{B, Utf8String, adj}; adj(B(v: 1)) ++ \"${B(v: 2)}${B(v: 3)}\" };\n",
    )?;
    let ws2 = load_workspace_from_file(&e2, &PackageConfig::default())?;
    assert!(!ws2.has_errors() && link_workspace_to_source(&ws2).contains("adj"));
    Ok(())
}

/// 12. `workspace_ext` pruning + `workspace_diags` legacy local stripping.
#[test]
fn workspace_ext_pruning_and_legacy_local_strip_coverage() -> TestRes {
    let dir = DirGuard::new("ws_ext_diags")?;
    let lz = dir.path().join("libzed");
    fs::create_dir_all(lz.join("src/core"))?;
    fs::write(
        lz.join("zed.manifest"),
        "version = \"0.1.0\";\ncprefix = \"libzed\";\n",
    )?;
    fs::write(
        lz.join("src/core/helper.zed"),
        concat!(
            "struct Pair { a: int, b: int }\n",
            "struct Boxed { import Pair }\n",
            "take_pair(a: int, b: int) -> int = a + b;\n",
            "leaf(x: int) -> int = x + 1;\n",
            "use_puns(a: int, b: int) -> int = { r = ({ a, b }); take_pair(a:, b:) + r.a + r.b };\n",
            "use_match(v: int) -> int = match v { 0 -> leaf(0), n -> use_puns(n, 1) };\n",
            "used_fn(x: int) -> int = { _bx = Boxed(a: x, b: 2); use_match(x) };\n",
            "ov(x: int) -> int = x + 2;\n",
            "ov(x: int, y: int) -> int = x + y;\n",
            "@pure\n",
            "dead_annotated(x: int) -> int = x * 99;\n",
            "dead_private(x: int) -> Utf8String = \"dead=${x}\";\n",
        ),
    )?;
    let app = dir.path().join("app");
    fs::create_dir_all(&app)?;
    fs::write(app.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let entry = app.join("main.zed");
    fs::write(
        &entry,
        concat!(
            "import libzed.src.core.helper as h;\n",
            "compute(n: int) -> int = {\n",
            "    local a = h.used_fn(n);\n",
            "    local st = loop i { initial acc = 0; while i < 2; acc' = acc + a; };\n",
            "    local rec = { _x = st.acc; };\n",
            "    @pure local inner(k: int) -> int = k + h.ov(rec._x);\n",
            "    inner(a)\n",
            "};\n",
            "main() -> int = compute(4);\n",
        ),
    )?;
    let cfg = PackageConfig {
        syntax_mode: zed_syntax::SyntaxMode::Legacy,
        ignore_env_libzed: true,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    assert!(!ws.has_errors(), "diags={:?}", ws.diagnostics);
    let linked = link_workspace_to_source(&ws);
    assert!(linked.contains("used_fn"));
    assert!(!linked.contains("dead_annotated"));
    assert!(!linked.contains("dead_private"));
    Ok(())
}
