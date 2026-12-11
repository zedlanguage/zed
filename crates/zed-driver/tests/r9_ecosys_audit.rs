//! End-to-end Ring-2 ecosystem sign-off suite verifying:
//! 1. All pure-Zed conformance modules (`zed/apps/conformance.zed` and
//!    `zed/apps/conformance/{pins_diamond,pillars,corpus_backend}.zed`) pass LOC
//!    (`<= 500`), function-length (`<= 80`), parse, idempotent formatting,
//!    uniform-block typechecking, public hygiene, and 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols across `defined` and `undefined`, `0` host rpaths,
//!    `0` debug bytes, `live_objects() == 0`).
//! 2. Real live cross-pillar conformance exercising all sealed Ring-2 crates
//!    and `.zed` libraries together: `crypto`/`net`/`codec_wire`, `formats` +
//!    Postel 3-mode TSV (`zed_rt::codec_text::tsv`), `dataframe`, `codec_archive`
//!    (gzip/bzip2/xz/tar/zip/rar), `vfs`, `resource`/`port_policy` +
//!    `zed_check::effects::idempotent`, `layout_engine`, `benchmarks`, and
//!    `self_proofs`.
//! 3. Hash-scoped coexisting pure transitive dependency pins
//!    (`bytes <hex> <pkg>@<hash8>`) in `zed.pins` with live diamond graph
//!    verification, bit-exact Rust-vs-Zed BLAKE3 digest parity, and 6 fail-closed
//!    tamper negatives.
//! 4. Zero-shot 31-program `zed/corpus/` regression audit, `docs/reference_software.md`
//!    and `libzed` push-down audit, and pure-Zed native backend (`native_x64` /
//!    `native_arm64`) vs. Cranelift/LLVM parity and performance sign-off.

#![forbid(unsafe_code)]

#[path = "r9_ecosys_audit/harness.rs"]
mod harness;

use std::fs;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use harness::{
    CONFORMANCE_FILES, CompiledBundle, TempDirGuard, TestRes, alloc_bytes, alloc_ints, bw,
    check_hygiene, check_max_fn_loc, compose_conformance_bundle, compose_pillars_src,
    decode_canonical_trace, discover_libzed_root, parse_surface_i64, read_rel, release_all,
    repo_root, run_zed_entry_int, verify_four_way_and_elf,
};
use zed_check::{
    CoalesceStep, EffectOpNode, FrameWriteRecord, IdempotencyReason, LivePatchTierDecision,
    SpeculationKind, WriteIdempotency, can_promote_idempotent_rewind,
    check_speculation_rejects_idempotent_write, compose_effect_sequence,
    plan_adjacent_write_coalescing,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, compute_package_bytes_digest,
    format_source_with_mode, verify_differential, verify_differential_with_mode,
};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{PinFile, PinKind};
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveError, ArchiveLimits, RarMethod, ZipMethod, bzip2_encode, crc32_bzip2,
    crc32_ieee, gzip_encode, rar_decode, rar5_encode, tar_decode_auto, tar_encode, xz_encode,
    zip_decode, zip_encode,
};
use zed_rt::codec_text::tsv::{TsvConfig, TsvRow, decode_tsv, encode_tsv};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, MaterializationPlan, TempDirCap, VfsCachePolicy, VfsSlice,
};
use zed_rt::{
    BackoffSchedule, DEFAULT_STACK_LIMIT, FailureAtom, IoReason, ManagedResource, ManualClock,
    OwnedWord, PolicyError, ResourceSpec, ResourceTracker, RetryPolicy, RtContext,
    WriteIdempotencyPolicy,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parse_module_with_mode;

const EXPECTED_CORE_MODS: &str = "core/brand sys/cli codec/base text/diag core/ds sys/fs algo/graph core/hash core/intern text/log math/num sys/parallel sys/proc text/text";
const EXPECTED_PUSHDOWN_MODS: &str = "algo/incremental algo/peg algo/fixpoint algo/egraph math/tensor_ad sys/cache algo/diff_patch proto/json_rpc";

struct AuditHandle {
    tag: u64,
    closes: Arc<AtomicU64>,
    errors: Arc<AtomicU64>,
}

struct AuditResSpec;

impl ResourceSpec<AuditHandle, (u64, Arc<AtomicU64>, Arc<AtomicU64>), &'static str>
    for AuditResSpec
{
    const TYPE_NAME: &'static str = "AuditHandle";

    fn init(
        (tag, closes, errors): (u64, Arc<AtomicU64>, Arc<AtomicU64>),
    ) -> Result<AuditHandle, &'static str> {
        Ok(AuditHandle {
            tag,
            closes,
            errors,
        })
    }

    fn on_error(resource: &AuditHandle, _err: FailureAtom) {
        resource.errors.fetch_add(1, Ordering::AcqRel);
    }

    fn close(resource: AuditHandle) {
        resource.closes.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn r9_ecosys_conformance_modules_four_way_parity_and_hygiene() -> TestRes {
    for &(tag, rel, want) in &CONFORMANCE_FILES {
        let src = read_rel(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "[{rel}] {loc} LOC > 500");
        check_max_fn_loc(rel, &src, 80);
        check_hygiene(rel, &src)?;
        let eval_src = if tag == "pillars" {
            compose_pillars_src()?
        } else {
            src
        };
        let elf_sz = verify_four_way_and_elf(&format!("ecosys_{tag}"), &eval_src, want)?;
        eprintln!("[r9_ecosys_audit] {rel}: {loc} LOC, 4-way={want}, ELF={elf_sz} B");
    }

    // Compose ALL 4 conformance modules collision-free and verify 4-way + stripped ELF!
    let composed = compose_conformance_bundle(
        "if cf_run_all_pillars() == 6 && cp_self_check() == 222 && cb_self_check() == 318 && ec_self_check() == 531 { 1 } else { 0 }",
    )?;
    let composed_sz = verify_four_way_and_elf("ecosys_composed", &composed, "int:1")?;
    eprintln!("[r9_ecosys_audit] composed 4-module bundle: 4-way=int:1, ELF={composed_sz} B");
    Ok(())
}

#[test]
fn r9_ecosys_live_all_pillars_cross_check() -> TestRes {
    // 1. Live execution of all sealed pure-Zed Ring-2 libraries & apps (`live_objects() == 0`).
    for &(tag, rel, fn_opt) in &[
        ("crypto", "zed/lib/crypto.zed", None),
        ("net", "zed/lib/net.zed", None),
        ("codec_wire", "zed/lib/codec_wire.zed", None),
        ("formats", "zed/lib/formats.zed", None),
        ("dataframe", "zed/lib/dataframe.zed", None),
        ("layout_engine", "zed/apps/layout_engine.zed", None),
        ("benchmarks", "zed/apps/benchmarks.zed", None),
        ("self_proofs", "zed/verify/self_proofs.zed", None),
    ] {
        let rv = run_zed_entry_int(tag, rel, fn_opt)?;
        if tag == "crypto" {
            assert_eq!(
                rv, 1111,
                "[{tag}] crypto self-check expected 1111, got {rv}"
            );
        } else {
            assert!(rv > 0, "[{tag}] self-check returned non-positive {rv}");
        }
    }

    // 2. Live Postel 3-mode TSV (`zed_rt::codec_text::tsv`): encode, decode & strict rejection.
    let strict_cfg = TsvConfig::iana_strict();
    let mut tsv_strict = String::new();
    encode_tsv(
        &[&["alice", "100"], &["bob", "200"]],
        &strict_cfg,
        &mut tsv_strict,
    )?;
    let mut decoded_strict: Vec<TsvRow> = Vec::new();
    decode_tsv(&tsv_strict, &strict_cfg, 0, None, &mut decoded_strict)?;
    assert_eq!(decoded_strict.len(), 2);
    assert_eq!(decoded_strict[0].fields, vec!["alice", "100"]);
    let mut bad_strict = String::new();
    assert!(encode_tsv(&[&["bad\tfield", "1"]], &strict_cfg, &mut bad_strict).is_err());

    let esc_cfg = TsvConfig::iana_escaped();
    let mut tsv_esc = String::new();
    encode_tsv(&[&["a\tb\nc", "x\\y"]], &esc_cfg, &mut tsv_esc)?;
    let mut decoded_esc: Vec<TsvRow> = Vec::new();
    decode_tsv(&tsv_esc, &esc_cfg, 0, None, &mut decoded_esc)?;
    assert_eq!(decoded_esc[0].fields, vec!["a\tb\nc", "x\\y"]);

    let q_cfg = TsvConfig::quoted_rfc4180();
    let mut tsv_q = String::new();
    encode_tsv(&[&["q\"val\t1", "ok"]], &q_cfg, &mut tsv_q)?;
    let mut decoded_q: Vec<TsvRow> = Vec::new();
    decode_tsv(&tsv_q, &q_cfg, 0, None, &mut decoded_q)?;
    assert_eq!(decoded_q[0].fields, vec!["q\"val\t1", "ok"]);

    // 3. Live archive codecs (`zed_rt::codec_archive`): pack TSV + payload across all formats.
    let lim = ArchiveLimits::default();
    let entries = vec![
        ArchiveEntry::file("data/strict.tsv", tsv_strict.into_bytes()),
        ArchiveEntry::file("data/check.txt", b"123456789".to_vec()),
    ];
    let raw_tar = tar_encode(&entries)?;
    for wrapped in [
        gzip_encode(&raw_tar),
        bzip2_encode(&raw_tar),
        xz_encode(&raw_tar),
    ] {
        assert_eq!(tar_decode_auto(&wrapped, &lim)?, entries);
    }
    for zm in [ZipMethod::Stored, ZipMethod::Deflate] {
        assert_eq!(zip_decode(&zip_encode(&entries, zm)?, &lim)?, entries);
    }
    for rm in [RarMethod::Stored, RarMethod::LzssHuffman] {
        assert_eq!(rar_decode(&rar5_encode(&entries, rm)?, &lim)?, entries);
    }
    assert!(matches!(
        tar_encode(&[ArchiveEntry::file("../escape.txt", vec![1])]),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));
    assert_eq!(crc32_ieee(b"123456789"), 0xcbf4_3926);
    assert_eq!(crc32_bzip2(b"123456789"), 0xfc89_1918);

    // 4. Live Perceus VFS (`zed_rt::vfs`): zero-copy nested slices & 4-plan cost policy.
    let tmp = TempDirGuard::new("vfs")?;
    let policy = VfsCachePolicy {
        mem_cache_threshold: 32_768,
        max_mem_cache_bytes: 1_048_576,
        max_spill_bytes: 4_194_304,
        temp_dir_cap: Some(TempDirCap::from_dir(tmp.path())?),
    };
    let _budget = InflationBudgetConfig::default();
    assert_eq!(
        policy.decide_materialization("a", true, 65_536, AccessHint::RandomAccess)?,
        MaterializationPlan::ZeroCopySlice
    );
    assert_eq!(
        policy.decide_materialization("b", false, 16_384, AccessHint::SingleSequential)?,
        MaterializationPlan::StreamDirect
    );
    assert_eq!(
        policy.decide_materialization(
            "c",
            false,
            16_384,
            AccessHint::RepeatedReads { expected_reads: 4 }
        )?,
        MaterializationPlan::TransientMemCache
    );
    assert_eq!(
        policy.decide_materialization("d", false, 65_536, AccessHint::NestedContainer)?,
        MaterializationPlan::SpillTempFile
    );
    let sub = VfsSlice::from_bytes(vec![9u8; 4096])
        .subslice(100, 1024)?
        .subslice(24, 256)?;
    assert_eq!((sub.offset(), sub.len()), (124, 256));

    // 5. Live PerceusResource + WriteIdempotencyPolicy + `zed_check::effects::idempotent`.
    let closes = Arc::new(AtomicU64::new(0));
    let errors = Arc::new(AtomicU64::new(0));
    let tracker = ResourceTracker::new();
    {
        let r1 = ManagedResource::acquire_with_deps::<_, _, AuditResSpec>(
            (7, Arc::clone(&closes), Arc::clone(&errors)),
            Vec::new(),
            Some(tracker.clone()),
        )?;
        let r2 = r1.clone();
        // Default onError is non-closing: sibling holder stays open & usable!
        assert!(!r1.notify_error(FailureAtom::io_lost()));
        assert_eq!(errors.load(Ordering::Acquire), 1);
        assert_eq!(r2.with_ref(|h| h.tag)?, 7);
        // Atomic idempotent close_once (`1 == 2`): second close is a no-op!
        assert!(r1.close());
        assert!(!r2.close());
    }
    assert_eq!(closes.load(Ordering::Acquire), 1);
    assert!(tracker.is_conserved());

    let retry = RetryPolicy::new(3, BackoffSchedule::Constant { delay_ns: 5_000 });
    let mut clock = ManualClock::new(0);
    assert!(matches!(
        retry.execute_checked(
            WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE,
            &mut clock,
            None,
            |_, _| Ok::<u32, PolicyError>(1),
        ),
        Err(PolicyError::NonIdempotentRetry { .. })
    ));
    let ok_retry = retry.execute_checked(
        WriteIdempotencyPolicy::IDEMPOTENT_WRITE,
        &mut clock,
        None,
        |attempt, _| {
            if attempt == 0 {
                Err(PolicyError::Io(IoReason::Busy))
            } else {
                Ok(42_u32)
            }
        },
    )?;
    assert_eq!(ok_retry.value, 42);

    let sp = Span::new(FileId(0), BytePos(0), BytePos(8));
    let mut w_idemp = EffectOpNode::write("kv.put", 1, Some(10), true, sp);
    w_idemp.has_distinct_keys_proof = true;
    w_idemp.arg_digest = Some([7u8; 32]);
    let summary = compose_effect_sequence(&[w_idemp.clone(), w_idemp.clone()]);
    assert_eq!(summary.classify(), WriteIdempotency::IdempotentWrite);
    assert_eq!(
        summary.reason,
        IdempotencyReason::DisjointKeyIdempotentWrites
    );
    assert!(
        check_speculation_rejects_idempotent_write(
            &summary,
            SpeculationKind::SpeculativeSelect,
            "kv.put",
            sp
        )
        .is_err()
    );
    let step = CoalesceStep {
        op: w_idemp,
        arg_digest: [7u8; 32],
        is_barrier: false,
    };
    let cplan = plan_adjacent_write_coalescing(&[step.clone(), step]);
    assert_eq!(cplan.kept_indices, vec![0]);
    let rec = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: [7u8; 32],
        idempotent_write: true,
        key_id: Some(10),
        has_distinct_keys_proof: true,
    };
    assert_eq!(
        can_promote_idempotent_rewind(std::slice::from_ref(&rec), std::slice::from_ref(&rec)),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 1,
        }
    );

    // 6. Live pure-Zed `pillars.zed` multi-port interleaving & ZipSlip regressions.
    let pillars_b = CompiledBundle::compile("pillars.zed", &compose_pillars_src()?)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_w = bw(false)?;
    let k_rmw = alloc_ints(&mut ctx, &[1, 1, 2])?;
    let p_rmw = alloc_ints(&mut ctx, &[1, 2, 1])?;
    let v_rmw = alloc_ints(&mut ctx, &[0, 0, 7])?;
    assert_eq!(
        pillars_b.call_surface(
            &mut ctx,
            "cf_compose_idemp_ok",
            &[&k_rmw, &p_rmw, &v_rmw, &f_w]
        )?,
        "false"
    );
    let k_wr = alloc_ints(&mut ctx, &[2, 2, 2])?;
    let v_diff = alloc_ints(&mut ctx, &[7, 8, 9])?;
    assert_eq!(
        pillars_b.call_surface(
            &mut ctx,
            "cf_compose_idemp_ok",
            &[&k_wr, &p_rmw, &v_diff, &f_w]
        )?,
        "false"
    );
    let v_same = alloc_ints(&mut ctx, &[7, 8, 7])?;
    assert_eq!(
        pillars_b.call_surface(
            &mut ctx,
            "cf_compose_idemp_ok",
            &[&k_wr, &p_rmw, &v_same, &f_w]
        )?,
        "true"
    );
    for bad in [&b"."[..], &b"a/./b"[..], &b"C:foo"[..]] {
        let bw_p = alloc_bytes(&mut ctx, bad)?;
        let out = pillars_b.call_surface(&mut ctx, "cf_archive_path_safe", &[&bw_p])?;
        ctx.heap.release(bw_p)?;
        assert_eq!(out, "#unsafeArchivePath");
    }
    let ok_p = alloc_bytes(&mut ctx, b"a/b")?;
    assert_eq!(
        pillars_b.call_surface(&mut ctx, "cf_archive_path_safe", &[&ok_p])?,
        "3"
    );
    release_all(
        &mut ctx,
        [f_w, k_rmw, p_rmw, v_rmw, k_wr, v_diff, v_same, ok_p],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_ecosys_hash_scoped_diamond_pins_and_tamper_rejection() -> TestRes {
    // 1. Build a REAL two-version pure diamond dependency graph on disk:
    //    `root -> { pkg_a -> util@hashA, pkg_b -> util@hashB }`
    let tmp = TempDirGuard::new("diamond")?;
    let dir_a = tmp.path().join("util_v1");
    let dir_b = tmp.path().join("util_v2");
    fs::create_dir_all(&dir_a)?;
    fs::create_dir_all(&dir_b)?;
    let src_a = b"util_v1_calc(x: int) -> { score: int } = { score: x + 10 };\n";
    let src_b = b"util_v2_calc(x: int) -> { score: int } = { score: x * 3 };\n";
    fs::write(dir_a.join("util.zed"), src_a)?;
    fs::write(dir_b.join("util.zed"), src_b)?;

    let dig_a = compute_package_bytes_digest(&dir_a)?;
    let dig_b = compute_package_bytes_digest(&dir_b)?;
    assert_ne!(dig_a, dig_b);
    let hex_a = dig_a.to_hex();
    let hex_b = dig_b.to_hex();
    let key_a = format!("util@{}", &hex_a[..8]);
    let key_b = format!("util@{}", &hex_b[..8]);
    let pins_text = format!("bytes {hex_a} {key_a}\nbytes {hex_b} {key_b}\n");

    // 2. Verify live Rust `zed_resolve::PinFile` parses BOTH coexisting hash-scoped entries!
    let mut pf = PinFile::parse(FileId(0), &pins_text).map_err(|e| format!("{e:?}"))?;
    assert_eq!(pf.entries.len(), 2);
    pf.sort_canonical();
    let canon1 = pf.format_canonical();
    let pf2 = PinFile::parse(FileId(0), &canon1).map_err(|e| format!("{e:?}"))?;
    assert_eq!(pf2.format_canonical(), canon1);
    let idx = pf2.index();
    assert_eq!(
        idx.get(&PinKind::Bytes, &key_a).map(|e| e.digest),
        Some(dig_a)
    );
    assert_eq!(
        idx.get(&PinKind::Bytes, &key_b).map(|e| e.digest),
        Some(dig_b)
    );

    // Structural record interoperability across both coexisting pure versions (zero link collision!).
    let diamond_prog = format!(
        "{}\n{}\n\
         pkg_a_run(x: int) -> int = util_v1_calc(x).score;\n\
         pkg_b_run(x: int) -> int = util_v2_calc(x).score;\n\
         main() -> int = pkg_a_run(7) + pkg_b_run(7);\n",
        std::str::from_utf8(src_a)?,
        std::str::from_utf8(src_b)?
    );
    let rep = verify_differential(
        "ecosys_diamond_interop",
        &diamond_prog,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, "int:38");
    assert_eq!(rep.aot_canonical, "int:38");

    // 3. Bit-for-bit Rust-vs-Zed BLAKE3 & diamond verification via `pins_diamond.zed`!
    let bundle = CompiledBundle::compile(
        "pins_diamond.zed",
        &read_rel("zed/apps/conformance/pins_diamond.zed")?,
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rel_w = alloc_bytes(&mut ctx, b"util.zed")?;
    let a_w = alloc_bytes(&mut ctx, src_a)?;
    let b_w = alloc_bytes(&mut ctx, src_b)?;
    let zed_hex_a = bundle.call_surface(&mut ctx, "cp_pkg_bytes_hex", &[&rel_w, &a_w])?;
    let zed_hex_b = bundle.call_surface(&mut ctx, "cp_pkg_bytes_hex", &[&rel_w, &b_w])?;
    let rust_arr_a = format!(
        "[{}]",
        hex_a
            .as_bytes()
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    );
    let rust_arr_b = format!(
        "[{}]",
        hex_b
            .as_bytes()
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    );
    assert_eq!(
        zed_hex_a, rust_arr_a,
        "Rust vs Zed BLAKE3 mismatch on util_v1"
    );
    assert_eq!(
        zed_hex_b, rust_arr_b,
        "Rust vs Zed BLAKE3 mismatch on util_v2"
    );

    let pins_w = alloc_bytes(&mut ctx, pins_text.as_bytes())?;
    let ka_w = alloc_bytes(&mut ctx, key_a.as_bytes())?;
    let kb_w = alloc_bytes(&mut ctx, key_b.as_bytes())?;
    let f_w = bw(false)?;
    let t_w = bw(true)?;
    let ok_s = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[
            &pins_w, &ka_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w,
        ],
    )?;
    assert!(
        ok_s.contains("status: 0") && ok_s.contains("coexisting: 2"),
        "got {ok_s}"
    );

    // 4. Six fail-closed tamper negatives!
    // (a) 1-byte tamper in util_v1 payload -> status -15 (#pinDigestMismatch).
    let mut tampered_a = src_a.to_vec();
    tampered_a[0] ^= 1;
    let ta_w = alloc_bytes(&mut ctx, &tampered_a)?;
    let s_tamper = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[
            &pins_w, &ka_w, &rel_w, &ta_w, &f_w, &kb_w, &rel_w, &b_w, &f_w,
        ],
    )?;
    assert!(
        s_tamper.contains("status: -15"),
        "expected -15, got {s_tamper}"
    );

    // (b) Forged `@hash8` qualifier mismatch -> status -14 (#pinHashQualifierMismatch).
    let bad_qual = format!("bytes {hex_a} util@deadbeef\nbytes {hex_b} {key_b}\n");
    let bq_w = alloc_bytes(&mut ctx, bad_qual.as_bytes())?;
    let s_qual = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[&bq_w, &ka_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w],
    )?;
    assert!(s_qual.contains("status: -14"), "expected -14, got {s_qual}");

    // (c) Unpinned transitive dependency -> status -16 (#pinUnpinnedDep).
    let kc_w = alloc_bytes(&mut ctx, b"util@00000000")?;
    let s_unpin = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[
            &pins_w, &kc_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w,
        ],
    )?;
    assert!(
        s_unpin.contains("status: -16"),
        "expected -16, got {s_unpin}"
    );

    // (d) Duplicate entry -> Rust PinFile Err + Zed status -13 (#pinDuplicateEntry).
    let dup_text = format!("bytes {hex_a} {key_a}\nbytes {hex_a} {key_a}\n");
    assert!(PinFile::parse(FileId(0), &dup_text).is_err());
    let dup_w = alloc_bytes(&mut ctx, dup_text.as_bytes())?;
    let s_dup = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[&dup_w, &ka_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w],
    )?;
    assert!(s_dup.contains("status: -13"), "expected -13, got {s_dup}");

    // (e) Uppercase/invalid hex digest -> Rust PinFile Err + Zed status -12 (#pinInvalidDigest).
    let bad_hex = format!("bytes {} {key_a}\n", hex_a.to_ascii_uppercase());
    assert!(PinFile::parse(FileId(0), &bad_hex).is_err());
    let bh_w = alloc_bytes(&mut ctx, bad_hex.as_bytes())?;
    let s_hex = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[&bh_w, &ka_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w],
    )?;
    assert!(s_hex.contains("status: -12"), "expected -12, got {s_hex}");

    // (f) C-FFI `libraries` dual-version coexistence -> status -17 (#pinFfiSymbolConflict).
    let s_ffi = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[
            &pins_w, &ka_w, &rel_w, &a_w, &t_w, &kb_w, &rel_w, &b_w, &f_w,
        ],
    )?;
    assert!(s_ffi.contains("status: -17"), "expected -17, got {s_ffi}");

    // (g) Same key with distinct pin kind (`git` vs `bytes`) -> NOT a duplicate!
    let multi_kind = format!("git {hex_a} {key_a}\n{pins_text}");
    let mk_w = alloc_bytes(&mut ctx, multi_kind.as_bytes())?;
    let s_mk = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[&mk_w, &ka_w, &rel_w, &a_w, &f_w, &kb_w, &rel_w, &b_w, &f_w],
    )?;
    assert!(
        s_mk.contains("status: 0") && s_mk.contains("entries: 3") && s_mk.contains("coexisting: 2"),
        "expected distinct kind accepted, got {s_mk}"
    );

    release_all(
        &mut ctx,
        [
            rel_w, a_w, b_w, pins_w, ka_w, kb_w, f_w, t_w, ta_w, bq_w, kc_w, dup_w, bh_w, mk_w,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

struct LiveCorpusPushdown {
    ids: Vec<i64>,
    is_pkg: Vec<i64>,
    ucnts: Vec<i64>,
    pflags: Vec<i64>,
    core_present: i64,
    pushdown_present: i64,
    compiler_leaks: i64,
}

fn collect_live_corpus_and_pushdown() -> Result<LiveCorpusPushdown, Box<dyn std::error::Error>> {
    // 1. Live 31/31 `zed/corpus/` parse + idempotent format + structural AST equality!
    let corpus_dir = repo_root().join("zed/corpus");
    let manifest = load_corpus(&corpus_dir)?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    assert_eq!(manifest.entries.len(), 31);

    let (mut ids, mut is_pkg, mut ucnts, mut pflags) = (
        Vec::with_capacity(31),
        Vec::with_capacity(31),
        Vec::with_capacity(31),
        Vec::with_capacity(31),
    );
    for prog in &manifest.entries {
        let files = prog.layout.all_source_files();
        ids.push(i64::from(prog.number));
        is_pkg.push(i64::from(prog.layout.is_package()));
        ucnts.push(files.len() as i64);
        let mut ok = true;
        for (idx, path) in files.iter().enumerate() {
            let src = fs::read_to_string(path)?;
            let name = path.to_string_lossy();
            let mode = SyntaxMode::DotAssign;
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(FileId(idx as u32), &src, &mut interner, mode);
            let f1 = format_source_with_mode(&name, &src, mode)?;
            let f2 = format_source_with_mode(&name, &f1.formatted, mode)?;
            let mut re_interner = Interner::new();
            let reparsed =
                parse_module_with_mode(FileId(idx as u32), &f1.formatted, &mut re_interner, mode);
            let ast_ok = check_modules_structurally_equal_with_mode(
                &parsed.arena,
                &interner,
                &parsed.top_decls,
                &reparsed.arena,
                &re_interner,
                &reparsed.top_decls,
                mode,
            )
            .is_ok();
            if !parsed.errors.is_empty()
                || !reparsed.errors.is_empty()
                || f1.formatted != f2.formatted
                || !ast_ok
            {
                ok = false;
            }
        }
        pflags.push(i64::from(ok));
    }

    // 2. Live `docs/reference_software.md` + `libzed/src` push-down audit!
    let ref_doc = read_rel("docs/reference_software.md")?;
    assert!(ref_doc.contains("FrankenTorch") && ref_doc.contains("libzed"));
    let libzed = discover_libzed_root()?;
    let lz_src = libzed.join("src");
    let mut present_stems = FastHashSet::default();
    let mut compiler_leaks = 0_i64;
    let mut dirs = vec![lz_src.clone()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir)? {
            let p = entry?.path();
            if p.is_dir() {
                dirs.push(p);
                continue;
            }
            if p.is_file()
                && p.extension().and_then(|e| e.to_str()) == Some("zed")
                && let Ok(rel) = p.strip_prefix(&lz_src)
                && let Some(stem) = rel
                    .to_string_lossy()
                    .replace('\\', "/")
                    .strip_suffix(".zed")
            {
                assert!(stem.contains('/'), "unexpected flat libzed/src/{stem}.zed");
                present_stems.insert(stem.to_owned());
                let body = fs::read_to_string(&p)?;
                let mut interner = Interner::new();
                let parsed =
                    parse_module_with_mode(FileId(0), &body, &mut interner, SyntaxMode::DotAssign);
                assert!(
                    parsed.errors.is_empty(),
                    "libzed/src/{stem}.zed: {:?}",
                    parsed.errors
                );
                if body.lines().any(|l| {
                    let t = l.trim_start();
                    t.starts_with("import zed.compiler") || t.starts_with("import zed.backend")
                }) {
                    compiler_leaks += 1;
                }
            }
        }
    }
    let core_present = EXPECTED_CORE_MODS
        .split_whitespace()
        .filter(|m| present_stems.contains(*m))
        .count() as i64;
    let pushdown_present = EXPECTED_PUSHDOWN_MODS
        .split_whitespace()
        .filter(|m| present_stems.contains(*m))
        .count() as i64;
    assert_eq!(core_present, 14);
    assert_eq!(pushdown_present, 8);
    assert_eq!(compiler_leaks, 0);
    Ok(LiveCorpusPushdown {
        ids,
        is_pkg,
        ucnts,
        pflags,
        core_present,
        pushdown_present,
        compiler_leaks,
    })
}

#[test]
fn r9_ecosys_corpus_31_and_pushdown_audit() -> TestRes {
    let live = collect_live_corpus_and_pushdown()?;

    // Feed live corpus & push-down metrics into `corpus_backend.zed` + test negatives!
    let bundle = CompiledBundle::compile(
        "corpus_backend.zed",
        &read_rel("zed/apps/conformance/corpus_backend.zed")?,
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let ids_w = alloc_ints(&mut ctx, &live.ids)?;
    let pkg_w = alloc_ints(&mut ctx, &live.is_pkg)?;
    let ucn_w = alloc_ints(&mut ctx, &live.ucnts)?;
    let pfl_w = alloc_ints(&mut ctx, &live.pflags)?;
    let c_ok = bundle.call_surface(
        &mut ctx,
        "cb_audit_corpus_31",
        &[&ids_w, &pkg_w, &ucn_w, &pfl_w],
    )?;
    assert!(
        c_ok.contains("status: 0")
            && c_ok.contains("passed_count: 31")
            && c_ok.contains("total_units: 39"),
        "unexpected corpus audit: {c_ok}"
    );
    let mut bad_pf = live.pflags;
    bad_pf[19] = 0;
    let bad_pfl_w = alloc_ints(&mut ctx, &bad_pf)?;
    let c_bad = bundle.call_surface(
        &mut ctx,
        "cb_audit_corpus_31",
        &[&ids_w, &pkg_w, &ucn_w, &bad_pfl_w],
    )?;
    assert!(c_bad.contains("status: -33"), "expected -33, got {c_bad}");

    let w_core = OwnedWord::int(live.core_present);
    let w_push = OwnedWord::int(live.pushdown_present);
    let w_leak = OwnedWord::int(live.compiler_leaks);
    let w1 = OwnedWord::int(1);
    let pd_ok = bundle.call_surface(
        &mut ctx,
        "cb_audit_pushdown",
        &[&w_core, &w_push, &w_leak, &w1],
    )?;
    assert!(
        pd_ok.contains("status: 0"),
        "unexpected pushdown audit: {pd_ok}"
    );
    let pd_bad =
        bundle.call_surface(&mut ctx, "cb_audit_pushdown", &[&w_core, &w_push, &w1, &w1])?;
    assert!(pd_bad.contains("status: -43"), "expected -43, got {pd_bad}");

    release_all(
        &mut ctx,
        [
            ids_w, pkg_w, ucn_w, pfl_w, bad_pfl_w, w_core, w_push, w_leak, w1,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_ecosys_pure_zed_backend_vs_cranelift_llvm_parity_and_signoff() -> TestRes {
    // 1. Collect 5 genuinely independent `zed-kernel` (ref) vs compiled AOT ELF (zed)
    //    traces: `native_x64`, `native_arm64`, `mlir_llvm`, shared integer arithmetic,
    //    and real IEEE-754 `-0.0` (`-1.0 * 0.0` -> `f64:0x8000000000000000`)!
    let mlir_src = format!(
        "{}\nmain() -> int = mlir_llvm_self_check();\n",
        read_rel("zed/backend/mlir_llvm.zed")?
    );
    let common = read_rel("zed/backend/lowzir_common.zed")?;
    let trace_progs: [(&str, String); 5] = [
        (
            "be_x64",
            format!("{common}\n\n{}", read_rel("zed/backend/native_x64.zed")?),
        ),
        (
            "be_arm64",
            format!("{common}\n\n{}", read_rel("zed/backend/native_arm64.zed")?),
        ),
        ("be_mlir", mlir_src),
        (
            "be_arith",
            "main() -> int = (17 + 25) * 3 - 25;\n".to_owned(),
        ),
        ("be_neg_zero", "main() -> f64 = -1.0 * 0.0;\n".to_owned()),
    ];
    let (mut ref_k, mut ref_lo, mut ref_hi, mut ref_tr) = (vec![], vec![], vec![], vec![]);
    let (mut zed_k, mut zed_lo, mut zed_hi, mut zed_tr) = (vec![], vec![], vec![], vec![]);
    for (tag, src) in &trace_progs {
        let rep = verify_differential_with_mode(
            tag,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let (rk, rlo, rhi, rtr) = decode_canonical_trace(&rep.kernel_canonical)?;
        let (zk, zlo, zhi, ztr) = decode_canonical_trace(&rep.aot_canonical)?;
        ref_k.push(rk);
        ref_lo.push(rlo);
        ref_hi.push(rhi);
        ref_tr.push(rtr);
        zed_k.push(zk);
        zed_lo.push(zlo);
        zed_hi.push(zhi);
        zed_tr.push(ztr);
    }
    assert_eq!(ref_lo[3], 101);
    assert_eq!(zed_lo[3], 101);
    assert_eq!((ref_k[4], ref_lo[4], ref_hi[4]), (2, 0, 0x8000_0000_i64));
    assert_eq!((zed_k[4], zed_lo[4], zed_hi[4]), (2, 0, 0x8000_0000_i64));

    // 2. 4-way differential parity + real stripped AOT ELF size (zero hardcoded verdicts).
    let composed = compose_conformance_bundle(
        "if cf_run_all_pillars() == 6 && cp_self_check() == 222 && cb_self_check() == 318 { 0 } else { -1 }",
    )?;
    let elf_bytes = verify_four_way_and_elf("ecosys_signoff", &composed, "int:0")?;
    assert!(elf_bytes < MAX_STANDALONE_AOT_BYTES);

    // 3. Measure actual Pre-PE vs Post-PE JIT execution time for `ref_work` / `zed_work`.
    let bundle_pre = CompiledBundle::compile_with_proof_opts("ecosys_pre.zed", &composed, false)?;
    let bundle = CompiledBundle::compile_with_proof_opts("ecosys_post.zed", &composed, true)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let t_pre = Instant::now();
    for _ in 0..32 {
        assert_eq!(
            bundle_pre.call_surface(&mut ctx, "cf_run_all_pillars", &[])?,
            "6"
        );
    }
    let ref_work = t_pre.elapsed().as_micros().max(1) as i64;
    let t_post = Instant::now();
    let mut pillars_live = 0_i64;
    for _ in 0..32 {
        pillars_live = bundle
            .call_surface(&mut ctx, "cf_run_all_pillars", &[])?
            .parse::<i64>()?;
    }
    let zed_work = t_post.elapsed().as_micros().max(1) as i64;

    // 4. Compute LIVE verdicts across all 5 dimensions via the composed pure-Zed bundle!
    let tmp = TempDirGuard::new("signoff_dia")?;
    let (da, db) = (tmp.path().join("a"), tmp.path().join("b"));
    fs::create_dir_all(&da)?;
    fs::create_dir_all(&db)?;
    let (sa, sb) = (b"f() -> int = 1;\n", b"f() -> int = 2;\n");
    fs::write(da.join("u.zed"), sa)?;
    fs::write(db.join("u.zed"), sb)?;
    let (ha, hb) = (
        compute_package_bytes_digest(&da)?.to_hex(),
        compute_package_bytes_digest(&db)?.to_hex(),
    );
    let (ka, kb) = (format!("u@{}", &ha[..8]), format!("u@{}", &hb[..8]));
    let pins_txt = format!("bytes {ha} {ka}\nbytes {hb} {kb}\n");
    let (pw, kaw, kbw, rw, aw, bw_a, fw) = (
        alloc_bytes(&mut ctx, pins_txt.as_bytes())?,
        alloc_bytes(&mut ctx, ka.as_bytes())?,
        alloc_bytes(&mut ctx, kb.as_bytes())?,
        alloc_bytes(&mut ctx, b"u.zed")?,
        alloc_bytes(&mut ctx, sa)?,
        alloc_bytes(&mut ctx, sb)?,
        bw(false)?,
    );
    let dia_s = bundle.call_surface(
        &mut ctx,
        "cp_verify_diamond_pins",
        &[&pw, &kaw, &rw, &aw, &fw, &kbw, &rw, &bw_a, &fw],
    )?;
    let (dia_st, dia_coex) = (
        parse_surface_i64(&dia_s, "status")?,
        parse_surface_i64(&dia_s, "coexisting")?,
    );
    release_all(&mut ctx, [pw, kaw, kbw, rw, aw, bw_a, fw])?;

    let live_cp = collect_live_corpus_and_pushdown()?;
    let (idw, pkgw, ucw, pfw) = (
        alloc_ints(&mut ctx, &live_cp.ids)?,
        alloc_ints(&mut ctx, &live_cp.is_pkg)?,
        alloc_ints(&mut ctx, &live_cp.ucnts)?,
        alloc_ints(&mut ctx, &live_cp.pflags)?,
    );
    let cor_s = bundle.call_surface(&mut ctx, "cb_audit_corpus_31", &[&idw, &pkgw, &ucw, &pfw])?;
    let (cor_st, cor_ok) = (
        parse_surface_i64(&cor_s, "status")?,
        parse_surface_i64(&cor_s, "passed_count")?,
    );
    let (wc, wp, wl, w1) = (
        OwnedWord::int(live_cp.core_present),
        OwnedWord::int(live_cp.pushdown_present),
        OwnedWord::int(live_cp.compiler_leaks),
        OwnedWord::int(1),
    );
    let pd_s = bundle.call_surface(&mut ctx, "cb_audit_pushdown", &[&wc, &wp, &wl, &w1])?;
    let pd_st = parse_surface_i64(&pd_s, "status")?;
    let pd_mods =
        parse_surface_i64(&pd_s, "core_count")? + parse_surface_i64(&pd_s, "pushdown_count")?;
    release_all(&mut ctx, [idw, pkgw, ucw, pfw, wc, wp, wl, w1])?;

    let (rk_w, rlo_w, rhi_w, rtr_w) = (
        alloc_ints(&mut ctx, &ref_k)?,
        alloc_ints(&mut ctx, &ref_lo)?,
        alloc_ints(&mut ctx, &ref_hi)?,
        alloc_ints(&mut ctx, &ref_tr)?,
    );
    let (zk_w, zlo_w, zhi_w, ztr_w) = (
        alloc_ints(&mut ctx, &zed_k)?,
        alloc_ints(&mut ctx, &zed_lo)?,
        alloc_ints(&mut ctx, &zed_hi)?,
        alloc_ints(&mut ctx, &zed_tr)?,
    );
    let (w_elf, w_zero, w_zw, w_rw, w_cap) = (
        OwnedWord::int(elf_bytes as i64),
        OwnedWord::int(0),
        OwnedWord::int(zed_work),
        OwnedWord::int(ref_work),
        OwnedWord::int(500),
    );
    let be_ok = bundle.call_surface(
        &mut ctx,
        "cb_verify_backend_signoff",
        &[
            &rk_w, &rlo_w, &rhi_w, &rtr_w, &zk_w, &zlo_w, &zhi_w, &ztr_w, &w_elf, &w_zero, &w_zero,
            &w_zero, &w_zw, &w_rw, &w_cap,
        ],
    )?;
    let (be_st, be_tr) = (
        parse_surface_i64(&be_ok, "status")?,
        parse_surface_i64(&be_ok, "traces_matched")?,
    );
    assert_eq!(
        (be_st, be_tr),
        (0, 5),
        "unexpected backend signoff: {be_ok}"
    );

    // Tamper negative: flip real `-0.0` sign bit to `+0.0` -> `-53` (#backendFloatBitMismatch)!
    let mut bad_hi = zed_hi;
    bad_hi[4] = 0;
    let bad_hi_w = alloc_ints(&mut ctx, &bad_hi)?;
    let be_bad = bundle.call_surface(
        &mut ctx,
        "cb_verify_backend_signoff",
        &[
            &rk_w, &rlo_w, &rhi_w, &rtr_w, &zk_w, &zlo_w, &bad_hi_w, &ztr_w, &w_elf, &w_zero,
            &w_zero, &w_zero, &w_zw, &w_rw, &w_cap,
        ],
    )?;
    assert!(be_bad.contains("status: -53"), "expected -53, got {be_bad}");

    // 5. Unified 5/5 sign-off call fed EXCLUSIVELY by live computed verdicts!
    let (w_pil, w_ds, w_dc, w_cs, w_co, w_ps, w_pm, w_bs, w_bt) = (
        OwnedWord::int(pillars_live),
        OwnedWord::int(dia_st),
        OwnedWord::int(dia_coex),
        OwnedWord::int(cor_st),
        OwnedWord::int(cor_ok),
        OwnedWord::int(pd_st),
        OwnedWord::int(pd_mods),
        OwnedWord::int(be_st),
        OwnedWord::int(be_tr),
    );
    let final_rep = bundle.call_surface(
        &mut ctx,
        "ec_signoff_all",
        &[
            &w_pil, &w_ds, &w_dc, &w_cs, &w_co, &w_ps, &w_pm, &w_bs, &w_bt, &w_elf,
        ],
    )?;
    assert!(
        final_rep.contains("status: 0")
            && final_rep.contains("dimensions_passed: 5")
            && final_rep.contains("backend_traces: 5"),
        "unexpected final signoff: {final_rep}"
    );
    release_all(
        &mut ctx,
        [
            rk_w, rlo_w, rhi_w, rtr_w, zk_w, zlo_w, zhi_w, ztr_w, bad_hi_w, w_elf, w_zero, w_zw,
            w_rw, w_cap, w_pil, w_ds, w_dc, w_cs, w_co, w_ps, w_pm, w_bs, w_bt,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
