//! End-to-end integration tests for Batch 3 `R9` Rust features:
//! 1. `R9-02c/ecosys-audit`: hash-scoped coexisting pure diamond pins
//!    (`bytes <hex> <pkg>@<hash8>`) parsing, canonical emission, `O(1)` lookup,
//!    and fail-closed tamper / truncation / ambient-capability rejection.
//! 2. `R9-02c/archive-codecs`: `bzip2`/`xz`/`rar` (v4 & v5) codec encode/decode,
//!    anti-zip-bomb (`MAX_DECOMPRESSED_BYTES` + ratio limit) and path-traversal
//!    negative controls, and 4-way differential `< 1 MB` stripped ELF parity.
//! 3. `R9-01a/{lsp-features,agent-api}`: semantic `query_source` (`--type`,
//!    `--pure`, `--no-writes`, `--by-hash`, `--duplicates`) and tool-only pure
//!    `//>` watch probes with α-hash caching, impure fail-closed rejection,
//!    `P13` ZIR invariance, and 1-click promote-to-`test { ... }` execution.
//! 4. `R9-00b/repl-futamura`: 4-mode inverse-Futamura `live_eval` (`M1..M4`) +
//!    W^X `LiveCodeTable` tier promotion and epoch reclamation (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DepPurity, DiamondDepSpec, DiamondPinError, DiamondPinIndex, EvalCap,
    ExecutionTier, HASH_QUALIFIER_LEN, HashScopedPinKey, LiveCodeTable, LivePatchCap,
    LiveTableConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PinFile, PinKind, QueryMode,
    ReactivityProfile, RunConfig, SyntaxMode, WatchProbeCache, WatchProbeError, WatchProbeSite,
    compile_source, compile_source_to_native, compile_source_to_zir, compile_zir_to_native,
    compute_unit_alpha_hashes, emit_canonical_diamond_pins, evaluate_watch_probes,
    extract_decl_entries, extract_watch_probes, find_alpha_duplicate_groups,
    find_zir_duplicate_groups, interpret_source, interpret_zir, parse_and_validate_diamond_pins,
    pin_workspace, promote_probe_to_test_row, query_file, query_source, render_query,
    resolve_diamond_pins, run_native_handle, run_tests_source, verify_differential_with_mode,
};
use zed_hash::{Domain, Hasher};
use zed_kernel::Value;
use zed_resolve::{ByteEntryKind, PackageByteEntry};
use zed_rt::codec_archive::{RAR4_MAGIC, bzip2_encode, crc32_ieee, xz_encode};
use zed_rt::codec_value::{CodecValue as V, MAX_DECOMPRESSED_BYTES, apply_codec, valid_param};
use zed_span::FileId;
use zed_zir::alpha_hash_module;

type TestRes = Result<(), Box<dyn Error>>;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("zed-r9-b3-g6-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn build_rar4_stored(name: &[u8], payload: &[u8], bad_crc: bool) -> Vec<u8> {
    let mut out = RAR4_MAGIC.to_vec();
    let mut mh = vec![0, 0, 0x73, 0, 0, 13, 0];
    mh.resize(13, 0);
    let mc = (crc32_ieee(&mh[2..]) & 0xffff) as u16;
    mh[0..2].copy_from_slice(&mc.to_le_bytes());
    out.extend_from_slice(&mh);
    let mut fh = vec![0, 0, 0x74, 0, 0];
    fh.extend_from_slice(&((32 + name.len()) as u16).to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.push(3);
    fh.extend_from_slice(&(crc32_ieee(payload) ^ u32::from(bad_crc)).to_le_bytes());
    fh.extend_from_slice(&[0, 0, 0, 0, 29, 0x30]);
    fh.extend_from_slice(&(name.len() as u16).to_le_bytes());
    fh.extend_from_slice(&[0; 4]);
    fh.extend_from_slice(name);
    let fc = (crc32_ieee(&fh[2..]) & 0xffff) as u16;
    fh[0..2].copy_from_slice(&fc.to_le_bytes());
    out.extend_from_slice(&fh);
    out.extend_from_slice(payload);
    out
}

#[test]
fn diamond_hash_scoped_pins_coexist_roundtrip_and_reject_tamper_or_ambient_caps() -> TestRes {
    assert_eq!(HASH_QUALIFIER_LEN, 8);
    let tmp = TempDir::new("diamond_pins")?;
    let dir_v1 = tmp.path.join("foo_v1");
    let dir_v2 = tmp.path.join("foo_v2");
    fs::create_dir_all(&dir_v1)?;
    fs::create_dir_all(&dir_v2)?;
    fs::write(dir_v1.join("lib.zed"), "calc(x: int) -> int = x + 10;\n")?;
    fs::write(dir_v2.join("lib.zed"), "calc(x: int) -> int = x * 3;\n")?;

    let spec_v1 = DiamondDepSpec::from_dir("foo", &dir_v1, DepPurity::Pure)?;
    let spec_v2 = DiamondDepSpec::from_dir("foo", &dir_v2, DepPurity::Pure)?;
    let spec_bar = DiamondDepSpec::from_entries(
        "vendor.bar",
        &[PackageByteEntry {
            rel_path: "bar.zed".to_owned(),
            kind: ByteEntryKind::File,
            content: b"id(x: int) -> int = x;\n".to_vec(),
        }],
        DepPurity::Pure,
    );
    assert_ne!(spec_v1.digest, spec_v2.digest);
    assert!(DiamondDepSpec::from_dir("missing", &tmp.path.join("nope"), DepPurity::Pure).is_err());

    // Emit canonical hash-scoped lockfile with coexisting `foo@<h1>` and `foo@<h2>`.
    let canonical =
        emit_canonical_diamond_pins(&[spec_v2.clone(), spec_v1.clone(), spec_bar.clone()], None)?;
    let pf = parse_and_validate_diamond_pins(FileId(0), &canonical)?;
    assert_eq!(pf.entries.len(), 3);
    assert_eq!(pf.format_canonical(), canonical);

    // O(1) zero-allocation lookup index verification.
    let idx = DiamondPinIndex::from_pin_file(&pf);
    assert_eq!(idx.len(), 3);
    assert!(!idx.is_empty());
    let key1 = HashScopedPinKey::from_package_and_digest("foo", spec_v1.digest)?;
    let key2 = HashScopedPinKey::from_package_and_digest("foo", spec_v2.digest)?;
    assert_eq!(key1.package(), "foo");
    assert_eq!(key1.hash8().len(), 8);
    assert_eq!(key1.to_string(), key1.canonical_key());
    assert!(key1.matches_digest(spec_v1.digest));
    assert!(!key1.matches_digest(spec_v2.digest));
    assert_eq!(key2.package(), "foo");
    assert_eq!(key2.hash8().len(), 8);
    assert_ne!(key1, key2);
    assert!(key2.matches_digest(spec_v2.digest));
    assert!(!key2.matches_digest(spec_v1.digest));
    assert_eq!(
        idx.lookup_bytes(&key1.canonical_key()),
        Some(spec_v1.digest)
    );
    assert!(idx.verify_digest_fast(&key1.canonical_key(), spec_v1.digest));
    assert!(!idx.verify_digest_fast(&key1.canonical_key(), spec_v2.digest));
    assert_eq!(
        idx.lookup_bytes(&key2.canonical_key()),
        Some(spec_v2.digest)
    );
    assert!(idx.verify_digest_fast(&key2.canonical_key(), spec_v2.digest));
    assert!(!idx.verify_digest_fast(&key2.canonical_key(), spec_v1.digest));
    assert_eq!(idx.lookup_bytes("foo@00000000"), None);

    // Resolve full coexisting pure diamond (including duplicate identical dep edge).
    let res = resolve_diamond_pins(
        &pf,
        &[
            spec_v1.clone(),
            spec_v1.clone(),
            spec_v2.clone(),
            spec_bar.clone(),
        ],
    )?;
    assert_eq!(res.resolved.len(), 3);
    assert_eq!(res.coexisting_packages.len(), 1);
    assert_eq!(res.coexisting_packages["foo"].len(), 2);
    assert!(
        res.resolved
            .iter()
            .filter(|r| r.scoped_key.package() == "foo")
            .all(|r| r.is_coexisting_diamond)
    );
    assert!(
        res.resolved
            .iter()
            .find(|r| r.scoped_key.package() == "vendor.bar")
            .is_some_and(|r| !r.is_coexisting_diamond)
    );

    // Unscoped single-version fallback works for non-diamond package.
    let mut single_pf = PinFile::new();
    single_pf.upsert(PinKind::Bytes, "vendor.bar".to_owned(), spec_bar.digest);
    let single_res = resolve_diamond_pins(&single_pf, std::slice::from_ref(&spec_bar))?;
    assert_eq!(single_res.resolved[0].matched_lockfile_key, "vendor.bar");
    assert!(single_res.coexisting_packages.is_empty());

    // Fail-closed negative controls:
    // (1) Malformed / truncated / uppercase / non-hex qualifiers.
    for bad_key in [
        "foo",
        "foo@deadbeef@00",
        "@deadbeef",
        "foo..bar@deadbeef",
        "foo@deadbee",
        "foo@deadbeef0",
        "foo@DEADBEEF",
        "foo@deadbeez",
    ] {
        assert!(
            matches!(
                HashScopedPinKey::parse(bad_key),
                Err(DiamondPinError::InvalidHashQualifier { .. })
            ),
            "expected InvalidHashQualifier for `{bad_key}`"
        );
    }
    // (2) Forged `@hash8` qualifier disagreeing with 64-char BLAKE3 digest.
    let forged = format!("bytes {} foo@00000000\n", spec_v1.digest.to_hex());
    assert!(matches!(
        parse_and_validate_diamond_pins(FileId(0), &forged),
        Err(DiamondPinError::QualifierDigestMismatch { .. })
    ));
    // (3) Underlying zed.pins syntax/duplicate error.
    assert!(matches!(
        parse_and_validate_diamond_pins(FileId(0), "bad line\n"),
        Err(DiamondPinError::PinParse(_))
    ));
    // (4) Tampered digest on single unscoped pin -> DigestMismatch.
    let tampered_digest = Hasher::hash_str(Domain::Source, "tampered");
    let mut bad_single = PinFile::new();
    bad_single.upsert(PinKind::Bytes, "vendor.bar".to_owned(), tampered_digest);
    assert!(matches!(
        resolve_diamond_pins(&bad_single, std::slice::from_ref(&spec_bar)),
        Err(DiamondPinError::DigestMismatch { .. })
    ));
    // (5) Missing transitive dependency -> UnpinnedDependency.
    let missing_spec = DiamondDepSpec {
        package: "ghost".to_owned(),
        digest: tampered_digest,
        purity: DepPurity::Pure,
    };
    assert!(matches!(
        resolve_diamond_pins(&pf, &[missing_spec]),
        Err(DiamondPinError::UnpinnedDependency { .. })
    ));
    // (6) Ambient-capability non-pure diamond conflicts (C-FFI, store grant, empty ambient).
    for bad_purity in [
        DepPurity::AmbientCapabilities {
            grants: vec!["foreign(c)".to_owned()],
            has_ffi_libraries: true,
        },
        DepPurity::AmbientCapabilities {
            grants: vec!["store(postgres)".to_owned()],
            has_ffi_libraries: false,
        },
        DepPurity::AmbientCapabilities {
            grants: Vec::new(),
            has_ffi_libraries: false,
        },
    ] {
        assert!(!bad_purity.is_pure());
        let amb_v2 = DiamondDepSpec {
            purity: bad_purity.clone(),
            ..spec_v2.clone()
        };
        assert!(matches!(
            emit_canonical_diamond_pins(&[spec_v1.clone(), amb_v2.clone()], None),
            Err(DiamondPinError::AmbientCapabilityDiamondConflict { .. })
        ));
        assert!(matches!(
            resolve_diamond_pins(&pf, &[spec_v1.clone(), amb_v2]),
            Err(DiamondPinError::AmbientCapabilityDiamondConflict { .. })
        ));
    }
    // Merging two ambient specs on same version still rejects diamond conflict with both grants.
    let amb_a = DiamondDepSpec {
        purity: DepPurity::AmbientCapabilities {
            grants: vec!["port(Socket)".to_owned()],
            has_ffi_libraries: false,
        },
        ..spec_v1.clone()
    };
    let amb_b = DiamondDepSpec {
        purity: DepPurity::AmbientCapabilities {
            grants: vec!["store(kv)".to_owned()],
            has_ffi_libraries: true,
        },
        ..spec_v1.clone()
    };
    let err = emit_canonical_diamond_pins(&[amb_a, amb_b, spec_v2], None)
        .err()
        .ok_or("expected ambient conflict")?;
    assert!(
        err.to_string().contains("port(Socket)")
            && err.to_string().contains("store(kv)")
            && err.to_string().contains("ffi:libraries"),
        "unexpected conflict message: {err}"
    );

    // (7) Live workspace `zed.pins` with forged `@hash8` fails closed via `pin_workspace`.
    let ws = tmp.path.join("ws");
    fs::create_dir_all(&ws)?;
    fs::write(ws.join("zed.manifest"), "version = \"0.1.0\"\n")?;
    fs::write(ws.join("main.zed"), "main() -> int = 1;\n")?;
    let fake_hex = Hasher::hash_str(Domain::Source, "dep").to_hex();
    fs::write(
        ws.join("zed.pins"),
        format!("bytes {fake_hex} dep@00000000\n"),
    )?;
    assert!(pin_workspace(&ws.join("main.zed"), true, false).is_err());
    Ok(())
}

#[test]
fn archive_codecs_bzip2_xz_rar_v4_v5_anti_bomb_path_traversal_and_four_way_elf() -> TestRes {
    assert_eq!(MAX_DECOMPRESSED_BYTES, 64 * 1024 * 1024);

    // 1. Direct `apply_codec` & `valid_param` checks for bzip2 (32), xz (33), rar Stored (39), rar LZSS (40).
    for (op, param, want) in [
        (32, 0, true),
        (-32, 1024, true),
        (32, 1024, false),
        (-32, -1, false),
        (-32, (MAX_DECOMPRESSED_BYTES + 1) as i64, false),
        (33, 0, true),
        (-33, 2048, true),
        (39, 0, true),
        (-39, 4096, true),
        (40, 0, true),
        (-40, 4096, true),
        (38, 39, true),
        (38, 40, true),
        (38, 36, false),
    ] {
        assert_eq!(valid_param(op, param), want, "valid_param({op}, {param})");
    }

    let entries = || {
        V::List(vec![
            V::Tuple(vec![
                V::Text("dir/".to_owned()),
                V::Int(1),
                V::Bytes((&[][..]).into()),
            ]),
            V::Tuple(vec![
                V::Text("dir/msg.txt".to_owned()),
                V::Int(0),
                V::Bytes(
                    b"hello-zed-rar-bzip2-xz-0123456789-hello-zed-rar"
                        .as_slice()
                        .into(),
                ),
            ]),
        ])
    };
    for op in [39, 40] {
        let wire = apply_codec(op, 0, entries()).map_err(|e| format!("{e:?}"))?;
        let V::List(decoded) = apply_codec(-op, 0, wire).map_err(|e| format!("{e:?}"))? else {
            return Err("expected decoded archive entry list".into());
        };
        assert_eq!(decoded.len(), 2);
        let wire_vfs = apply_codec(op, 0, entries()).map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            apply_codec(
                37,
                0,
                V::Tuple(vec![wire_vfs, V::Text("dir/msg.txt".to_owned())])
            )
            .map_err(|e| format!("{e:?}"))?,
            V::Bytes(
                b"hello-zed-rar-bzip2-xz-0123456789-hello-zed-rar"
                    .as_slice()
                    .into()
            )
        );
    }

    // 2. Real RAR4 v4 archive decode + corrupt CRC rejection through `apply_codec(-39, 0, ...)`.
    let r4_ok = build_rar4_stored(b"v4/hello.txt", b"rar4-payload", false);
    let V::List(r4_entries) =
        apply_codec(-39, 0, V::Bytes(r4_ok.into())).map_err(|e| format!("{e:?}"))?
    else {
        return Err("expected RAR4 entry list".into());
    };
    assert_eq!(r4_entries.len(), 1);
    let r4_bad_crc = build_rar4_stored(b"v4/hello.txt", b"rar4-payload", true);
    let crc_err = apply_codec(-39, 0, V::Bytes(r4_bad_crc.into()))
        .err()
        .ok_or("expected RAR4 CRC mismatch")?;
    assert_eq!(crc_err.layer, "rar");

    // 3. Anti-zip-bomb controls: bounded byte limit (`param > 0`) AND 100x compression ratio bomb!
    let big_payload = b"zed-anti-bomb-payload-0123456789-abcdefghij";
    let bz2_wire = bzip2_encode(big_payload);
    let xz_wire = xz_encode(big_payload);
    let rar_wire = match apply_codec(39, 0, entries()).map_err(|e| format!("{e:?}"))? {
        V::Bytes(b) => b.into_owned(),
        _ => return Err("expected bytes".into()),
    };
    let e_bz = apply_codec(-32, 8, V::Bytes(bz2_wire.into()))
        .err()
        .ok_or("bzip2 cap")?;
    assert_eq!(e_bz.layer, "bzip2");
    let e_xz = apply_codec(-33, 8, V::Bytes(xz_wire.into()))
        .err()
        .ok_or("xz cap")?;
    assert_eq!(e_xz.layer, "xz");
    let e_rar = apply_codec(-39, 8, V::Bytes(rar_wire.into()))
        .err()
        .ok_or("rar cap")?;
    assert_eq!(e_rar.layer, "rar");

    let zero_bomb = vec![0u8; 32_768];
    let bz_bomb = bzip2_encode(&zero_bomb);
    let xz_bomb = xz_encode(&zero_bomb);
    assert_eq!(
        apply_codec(-32, 0, V::Bytes(bz_bomb.into()))
            .err()
            .ok_or("bz bomb")?
            .layer,
        "bzip2"
    );
    assert_eq!(
        apply_codec(-33, 0, V::Bytes(xz_bomb.into()))
            .err()
            .ok_or("xz bomb")?
            .layer,
        "xz"
    );

    // 4. Anti-ZipSlip path-traversal rejection across encode and VFS reads.
    for bad_path in ["../escape.txt", "/etc/passwd", "a\\b.txt", "C:drive.txt"] {
        let make_bad = || {
            V::List(vec![V::Tuple(vec![
                V::Text(bad_path.to_owned()),
                V::Int(0),
                V::Bytes(b"x".as_slice().into()),
            ])])
        };
        for op in [34, 35, 39, 40] {
            assert!(
                apply_codec(op, 0, make_bad()).is_err(),
                "expected path traversal rejection for op={op} path={bad_path}"
            );
        }
    }

    // 5. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    //    `live_objects() == 0`) across `bzip2`, `xz`, `rar`, `rarArchive`, `rarCompressed`, `vfsList`/`vfsRead`,
    //    and error-atom parity in BOTH `SyntaxMode::Legacy` AND `SyntaxMode::DotAssign`!
    let legacy_prog = "\
main() -> (Any, Any, Any, Any, Any, Any, Any, Any) = {
    local entries = [(\"dir/a\", 0, Bytes(65, 66, 67, 65, 66, 67))];
    local bz_tar = bzip2().then(tar());
    local xz_tar = xz().then(tar());
    local bz_wire = bz_tar.encode(entries);
    local xz_wire = xz_tar.encode(entries);
    local rar_wire = rar().encode(entries);
    local rar_c_wire = rarCompressed().encode(entries);
    (
        bz_tar.decode(bz_wire),
        xz_tar.decode(xz_wire),
        rarArchive().decode(rar_wire),
        rarCompressed().decode(rar_c_wire),
        vfsList(rar_wire),
        vfsRead(rar_wire, \"dir/a\"),
        vfsRead(bz_wire, \"dir/a\"),
        rar().decode(Bytes(1, 2, 3))
    )
};
";
    let rep_legacy = verify_differential_with_mode(
        "r9_archive_codecs_legacy",
        legacy_prog,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(rep_legacy.kernel_canonical, rep_legacy.jit_pre_pe_canonical);
    assert_eq!(
        rep_legacy.kernel_canonical,
        rep_legacy.jit_post_pe_canonical
    );
    assert_eq!(rep_legacy.kernel_canonical, rep_legacy.aot_canonical);
    assert!(rep_legacy.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let dot_prog = "\
main() -> (Any, Any, Any) = {
    entries = [(\"sub/x\", 0, Bytes(7, 8, 9))];
    wire = rar().encode(entries);
    bad = rar().encode([(\"../evil\", 0, Bytes(1))]);
    (vfsRead(wire, \"sub/x\"), bzip2().decode(Bytes(0, 1)), bad)
};
";
    let rep_dot = verify_differential_with_mode(
        "r9_archive_codecs_dot",
        dot_prog,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep_dot.kernel_canonical, rep_dot.aot_canonical);
    assert!(rep_dot.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn semantic_queries_type_by_hash_and_duplicates_work_end_to_end() -> TestRes {
    let src = "\
add_one(x: int) -> int = x + 1;
inc_val(y: int) -> int = y + 1;
mul_two(a: int) -> int = a * 2;
pair_sum(a: int, b: int) -> int = a + b;
pair_swap(a: int, b: int) -> (int, bool) = (a + b, a < b);
read_rec(r: { x: int }) -> int = r.x;
maybe_pos(x: int) -> int | #notFound = if x > 0 { x } else { #notFound };
bounded(x: int) -> int[0..=10] = if x >= 0 && x <= 10 { x } else { 0 };
log_num(m: MainArgs, _x: int) -> Unit {
    m.stdout <- \"x\";
    ()
}
local _unused_a(p: int) -> int = { q = p + 3; q * 2 };
local _unused_b(r: int) -> int = { s = r + 3; s * 2 };
main() -> int = add_one(1) + inc_val(1) + mul_two(2) + pair_sum(1, 2) + bounded(5);
";
    // 1. `--type "int -> int"` matches `int -> int` and subtype `int -> int[0..=10]`!
    let q_ty = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "int -> int".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )?;
    assert_eq!(q_ty.mode, "type");
    let names: Vec<&str> = q_ty.hits.iter().map(|h| h.name.as_str()).collect();
    assert!(names.contains(&"add_one") && names.contains(&"inc_val") && names.contains(&"bounded"));
    assert!(
        !names.contains(&"pair_sum")
            && !names.contains(&"log_num")
            && !names.contains(&"maybe_pos")
    );
    assert!(render_query(&q_ty, true).contains("\"mode\":\"type\""));
    assert!(render_query(&q_ty, false).contains("type_match"));

    // Multi-arg, tuple, record, union/failure-atom, and zero-arg `--type` queries!
    let q_pair = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "(int, int) -> int".to_owned(),
            pure_only: false,
            no_writes: false,
        },
    )?;
    assert_eq!(q_pair.hits.len(), 1);
    assert_eq!(q_pair.hits[0].name, "pair_sum");

    let q_tuple = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "(int, int) -> (int, bool)".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )?;
    assert_eq!(q_tuple.hits.len(), 1);
    assert_eq!(q_tuple.hits[0].name, "pair_swap");

    let q_rec = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "{ x: int } -> int".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )?;
    assert_eq!(q_rec.hits.len(), 1);
    assert_eq!(q_rec.hits[0].name, "read_rec");

    let q_union = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "int -> int | #notFound".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )?;
    assert!(q_union.hits.iter().any(|h| h.name == "maybe_pos"));
    assert!(q_union.hits.iter().any(|h| h.name == "add_one"));

    let q_zero = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "() -> int".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )?;
    assert_eq!(q_zero.hits.len(), 1);
    assert_eq!(q_zero.hits[0].name, "main");

    // Effect filter: `log_num` matches without `--no-writes`, excluded with `--no-writes` or `--pure`.
    let q_io_all = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "(MainArgs, int) -> Unit".to_owned(),
            pure_only: false,
            no_writes: false,
        },
    )?;
    assert_eq!(q_io_all.hits.len(), 1);
    assert_eq!(q_io_all.hits[0].name, "log_num");
    let q_io_nowrite = query_source(
        "sem.zed",
        src,
        &QueryMode::TypeSig {
            sig: "(MainArgs, int) -> Unit".to_owned(),
            pure_only: false,
            no_writes: true,
        },
    )?;
    assert!(q_io_nowrite.hits.is_empty());

    // Fail-closed invalid/empty/injected `--type` queries.
    for bad_sig in [
        "",
        "NoSuchTypeXYZ -> int",
        "int -> ->",
        "int = 1",
        "int; injected() -> int = 1",
    ] {
        assert!(
            query_source(
                "sem.zed",
                src,
                &QueryMode::TypeSig {
                    sig: bad_sig.to_owned(),
                    pure_only: false,
                    no_writes: false,
                },
            )
            .is_err(),
            "expected error for bad --type `{bad_sig}`"
        );
    }

    // 2. `--duplicates` finds BOTH ZIR α-equivalent pair (`add_one`, `inc_val`) AND AST-fallback pair (`_unused_a`, `_unused_b`)!
    let q_dup = query_source("sem.zed", src, &QueryMode::Duplicates)?;
    assert_eq!(q_dup.mode, "duplicates");
    let dup_names: Vec<&str> = q_dup.hits.iter().map(|h| h.name.as_str()).collect();
    assert!(dup_names.contains(&"add_one") && dup_names.contains(&"inc_val"));
    assert!(dup_names.contains(&"_unused_a") && dup_names.contains(&"_unused_b"));
    assert!(!dup_names.contains(&"mul_two"));

    // 3. `--by-hash <hex>` finds both α-equivalent functions from one prefix!
    let unit = compile_source("sem.zed", src, CompileConfig::default())?;
    let sf = unit.sources.get(unit.file_id).ok_or("missing sf")?;
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        src.len(),
    );
    let hashes = compute_unit_alpha_hashes(&unit, &decls, src.len());
    let groups = find_alpha_duplicate_groups(&hashes);
    assert!(groups.len() >= 2);
    let add_hash = hashes
        .iter()
        .find(|h| h.name == "add_one")
        .ok_or("missing add_one hash")?
        .digest
        .to_hex();
    let q_bh = query_source(
        "sem.zed",
        src,
        &QueryMode::ByHash(format!("#{}", &add_hash[..12])),
    )?;
    assert_eq!(q_bh.hits.len(), 2);
    assert!(q_bh.hits.iter().any(|h| h.name == "add_one"));
    assert!(q_bh.hits.iter().any(|h| h.name == "inc_val"));

    // Direct ZIR duplicate group finder matches `add_one`/`inc_val`.
    let elab = unit.elaborated().ok_or("missing elab")?;
    let zgroups = find_zir_duplicate_groups(&elab.module, &unit.interner)?;
    assert!(!zgroups.is_empty());

    // Fail-closed invalid `--by-hash` inputs.
    for bad_hex in ["", "#zzzz", &"a".repeat(65)] {
        assert!(query_source("sem.zed", src, &QueryMode::ByHash(bad_hex.to_owned())).is_err());
    }

    // Multi-unit workspace `query_file` dispatches semantic modes cleanly.
    let tmp = TempDir::new("ws_sem_query")?;
    fs::write(tmp.path.join("zed.manifest"), "version = \"0.1.0\"\n")?;
    let mpath = tmp.path.join("main.zed");
    fs::write(&mpath, src)?;
    let ws_dup = query_file(&mpath, &QueryMode::Duplicates)?;
    assert!(ws_dup.hits.len() >= 2);
    Ok(())
}

#[test]
fn watch_probes_extract_evaluate_cache_reject_impure_and_promote_to_passing_tests() -> TestRes {
    let base_src = "\
double(x: int) -> int = x * 2;
add(a: int, b: int) -> int = a + b
test {
    (1, 2) -> 3,
}
zero_arg() -> int {
    99
}
do_io(m: MainArgs) -> Unit {
    m.stdout <- \"side-effect\";
    ()
}
/*
//> double(999)
*/
doc_str = \"\"\"
//> double(888)
\"\"\";
";
    let with_probes = format!(
        "{base_src}\n\
         //> double(21)\n\
         //> add(3, 4)\n\
         //> zero_arg()\n\
         //> 10 + 5\n\
         //>\n\
         //> 1 +\n\
         //> print(7)\n\
         //> 1 + \"bad\"\n"
    );

    // 1. Extraction ignores `//>` inside block comments & triple-quoted strings.
    let sites = extract_watch_probes(&with_probes);
    assert_eq!(sites.len(), 8);
    assert!(
        !sites
            .iter()
            .any(|s| s.expr.contains("999") || s.expr.contains("888"))
    );

    // 2. P13 invariance: `//>` comments have ZERO effect on compiled ZIR `alpha_hash_module`!
    let u_base = compile_source("base.zed", base_src, CompileConfig::default())?;
    let u_with = compile_source("with.zed", &with_probes, CompileConfig::default())?;
    let h_base = alpha_hash_module(&u_base.elaborated().ok_or("elab")?.module, &u_base.interner)?;
    let h_with = alpha_hash_module(&u_with.elaborated().ok_or("elab")?.module, &u_with.interner)?;
    assert_eq!(h_base, h_with);

    // 3. Evaluate probes in Legacy mode + verify α-hash caching on second pass.
    let mut cache = WatchProbeCache::default();
    assert!(cache.is_empty());
    let rep1 = evaluate_watch_probes(&with_probes, SyntaxMode::Legacy, &mut cache);
    assert_eq!(
        rep1.outcomes.len(),
        4,
        "outcomes: {:?}, rejected: {:?}",
        rep1.outcomes,
        rep1.rejected
    );
    assert_eq!(rep1.outcomes[0].value, "42");
    assert_eq!(rep1.outcomes[0].canonical_value, "int:42");
    assert!(!rep1.outcomes[0].cache_hit);
    assert_eq!(rep1.outcomes[1].value, "7");
    assert_eq!(rep1.outcomes[2].value, "99");
    assert_eq!(rep1.outcomes[3].value, "15");
    assert!(rep1.outcomes[3].promoted_test_row.is_none());

    // Rejected negatives: empty, parse error, impure `print(7)`, type error `1 + "bad"`.
    assert!(
        rep1.rejected
            .iter()
            .any(|e| matches!(e, WatchProbeError::EmptyProbe { .. }))
    );
    assert!(
        rep1.rejected
            .iter()
            .any(|e| matches!(e, WatchProbeError::ParseError { .. }))
    );
    assert!(
        rep1.rejected
            .iter()
            .any(|e| matches!(e, WatchProbeError::ImpureProbe { .. }))
    );
    assert!(
        rep1.rejected
            .iter()
            .any(|e| matches!(e, WatchProbeError::CompileError { .. }))
    );

    // Second pass hits α-hash cache for all 4 pure probes!
    assert_eq!(cache.len(), 4);
    let rep2 = evaluate_watch_probes(&with_probes, SyntaxMode::Legacy, &mut cache);
    assert!(rep2.outcomes.iter().all(|o| o.cache_hit));
    cache.clear();
    assert!(cache.is_empty());

    // 4. 1-click promote-to-`test { ... }` generates valid Zed that PASSES `run_tests_source`!
    let promo_double = rep1.outcomes[0]
        .promoted_test_row
        .as_ref()
        .ok_or("expected promoted row for double(21)")?;
    assert_eq!(promo_double.target_fn, "double");
    assert_eq!(promo_double.row_text, "21 -> 42,");
    assert!(!promo_double.patched_source.contains("//> double(21)"));
    let test_rep = run_tests_source(
        "promoted.zed",
        &promo_double.patched_source,
        &RunConfig::default(),
    )?;
    assert!(
        test_rep.passed >= 1 && test_rep.failed == 0,
        "test_rep={test_rep:?}"
    );

    // Promote onto block-body function `zero_arg()` AND onto existing `test { ... }` on `add`.
    let promo_zero = rep1.outcomes[2]
        .promoted_test_row
        .as_ref()
        .ok_or("promo zero")?;
    assert_eq!(promo_zero.row_text, "() -> 99,");
    let test_rep_zero = run_tests_source(
        "promoted_zero.zed",
        &promo_zero.patched_source,
        &RunConfig::default(),
    )?;
    assert!(
        test_rep_zero.passed >= 2 && test_rep_zero.failed == 0,
        "test_rep_zero={test_rep_zero:?}"
    );
    let promo_add = rep1.outcomes[1]
        .promoted_test_row
        .as_ref()
        .ok_or("promo add")?;
    assert_eq!(promo_add.row_text, "(3, 4) -> 7,");
    let test_rep_add = run_tests_source(
        "promoted_add.zed",
        &promo_add.patched_source,
        &RunConfig::default(),
    )?;
    assert!(
        test_rep_add.passed >= 2 && test_rep_add.failed == 0,
        "test_rep_add={test_rep_add:?}"
    );

    // Non-promotable negative controls.
    let bad_site = WatchProbeSite {
        line: 1,
        col: 1,
        line_span: (0, 0),
        expr: "unknown_fn(1)".to_owned(),
    };
    assert!(matches!(
        promote_probe_to_test_row(base_src, &bad_site, "1", SyntaxMode::Legacy),
        Err(WatchProbeError::NotPromotable { .. })
    ));

    // 5. DotAssign mode watch probes also work cleanly!
    let dot_src = "sq(x: int) -> int = { y = x * x; y };\n//> sq(9)\n";
    let rep_dot = evaluate_watch_probes(dot_src, SyntaxMode::DotAssign, &mut cache);
    assert_eq!(rep_dot.outcomes.len(), 1);
    assert_eq!(rep_dot.outcomes[0].value, "81");
    Ok(())
}

#[test]
fn inverse_futamura_four_modes_and_live_code_table_reclamation() -> TestRes {
    let cap = EvalCap::pure(1, "wire-test");
    let pcap = LivePatchCap::new(1, "wire-test");
    let src_v1 = "main(x: int) -> int = x * 2 + 3;\n";
    let src_v2 = "main(x: int) -> int = x * 5 - 1;\n";

    let zir_v1 = compile_source_to_zir(&cap, src_v1)?;
    let arg = [Value::Int(10_i64.into())];
    let m1 = interpret_source(&cap, src_v1, &arg)?;
    let m3 = interpret_zir(&cap, &zir_v1, &arg)?;
    let mut table = LiveCodeTable::new(
        LiveTableConfig::for_profile(ReactivityProfile::Playground).with_jit_threshold(2),
    );
    let h4 = compile_zir_to_native(&pcap, &zir_v1, &mut table)?;
    let m4 = run_native_handle(&table, &h4, &arg)?;
    let h24 = compile_source_to_native(&pcap, src_v1, &mut table)?;
    let m24 = run_native_handle(&table, &h24, &arg)?;
    assert_eq!(zir_v1.format_value_canonical(&m1)?, "int:23");
    assert_eq!(zir_v1.format_value_canonical(&m3)?, "int:23");
    assert_eq!(zir_v1.format_value_canonical(&m4)?, "int:23");
    assert_eq!(zir_v1.format_value_canonical(&m24)?, "int:23");

    // Adaptive `InterpretedZir -> NativeCodePage` promotion + live_replace_fn + epoch drain!
    let slot = table.live_add_fn(&pcap, zir_v1, ExecutionTier::InterpretedZir)?;
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );
    let _ = table.live_invoke(slot, &arg)?;
    let _ = table.live_invoke(slot, &arg)?;
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::NativeCodePage
    );
    let zir_v2 = compile_source_to_zir(&cap, src_v2)?;
    let ver = table.live_replace_fn(&pcap, slot, zir_v2.clone(), None)?;
    assert_eq!(ver, 2);
    let out_v2 = table.live_invoke(slot, &arg)?;
    assert_eq!(zir_v2.format_value_canonical(&out_v2)?, "int:49");
    let drained = table.drain_epochs();
    assert!(drained >= 1);
    assert_eq!(table.retired_code_pages(), 0);
    Ok(())
}
