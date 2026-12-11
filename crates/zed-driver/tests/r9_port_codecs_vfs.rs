//! End-to-end differential parity & 4-way verification suite for self-hosted
//! Postel TSV, archive compression/container codecs, and container-agnostic Perceus VFS:
//! 1. Parse, AST-verified idempotent formatting, `CheckConfig::UNIFORM_BLOCKS`,
//!    `<= 500` LOC cap, and collision-free unified merge across all 12 new
//!    self-hosted `.zed` runtime modules under `zed/bootstrap_full/rt/`.
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths,
//!    `live_objects() == 0`) on TSV, archive codecs, Perceus VFS, and the unified merge.
//! 3. Live Rust-vs-Zed differential equivalence against `zed_rt::codec_text::tsv`
//!    across all 3 Postel TSV modes, BOM, CRLF/LF/CR, UTF-8 scalar `(offset, line, col)`
//!    errors, header schemas, and ragged-row validation.
//! 4. Live Rust-vs-Zed bidirectional wire & fail-closed equivalence against
//!    `zed_rt::codec_archive` (`crc32`/`crc64`/`fnv1a_64`, `gzip`/DEFLATE, `bzip2`,
//!    `xz`/LZMA2, `tar`/`.tar.gz`/`.tar.bz2`/`.tar.xz`, `zip` Stored+DEFLATE+ZIP64,
//!    `rar` v4+v5, ZipSlip, anti-zip-bomb limits, and exact-match `O(1)` `ArchiveIndex`).
//! 5. Live Rust-vs-Zed equivalence against `zed_rt::vfs` (path & `!/` chain normalization,
//!    zero-copy nested `zip-in-zip`/`tar-in-zip`/`.tar.gz`, `VfsCachePolicy`,
//!    `NestedInflationAllowance`, `O(log K)` `VfsLruCache` eviction, and Perceus
//!    `TrackedFd`/`TrackedSpillFd` idempotent `close_once` + non-closing `on_error`
//!    zero-leak teardown).

#![forbid(unsafe_code)]

#[path = "r9_port_codecs_vfs/drivers.rs"]
mod drivers;
#[path = "r9_port_codecs_vfs/hardening.rs"]
mod hardening;
#[path = "r9_port_codecs_vfs/harness.rs"]
mod harness;
#[path = "r9_port_codecs_vfs/libzed_and_spill.rs"]
mod libzed_and_spill;
#[path = "r9_port_codecs_vfs/vfs_hardening.rs"]
mod vfs_hardening;

use std::fs;

use drivers::{
    ARCHIVE_TEST_DRIVER, COMPOSED_4WAY_1MB_CASES, STANDALONE_4WAY_CASES, TSV_TEST_DRIVER,
    UNIFIED_WORKFLOW_DRIVER, VFS_TEST_DRIVER,
};
use harness::{
    ALL_RT_ZED_MODULES, ARCHIVE_ZED_MODULES, CompiledJit, STANDALONE_RT_MODULES, TempDirGuard,
    TestRes, VFS_ZED_MODULES, assert_4way_and_elf_audit, build_valid_rar4_stored, bytes_to_pvec,
    call_err_bytes_tuple, call_err_cnt_bytes_triple, fresh_ctx, ints_to_pvec, load_merged,
    load_rt_zed, pvec_to_ints, vec_bytes_to_pvec, verify_zed_parse_and_format,
    verify_zed_source_clean,
};
use zed_rt::OwnedWord;
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveKind, ArchiveLimits, CompressionKind, EntryKind, RarMethod, ZipMethod,
    bzip2_decode, bzip2_encode, crc32_bzip2, crc32_ieee, crc64_xz, detect_archive,
    detect_compression, fnv1a_64_str, gzip_decode, gzip_encode, normalize_archive_path, rar_decode,
    rar5_encode, tar_decode_auto, tar_decode_raw, tar_encode, xz_decode, xz_encode, zip_decode,
    zip_encode,
};
use zed_rt::codec_text::csv::CsvHeaderSchema;
use zed_rt::codec_text::tsv::{
    TsvConfig, TsvMode, TsvRow, decode_tsv, decode_tsv_with_headers, encode_tsv_row,
};
use zed_rt::codec_text::{NewlineMode, TextCodecError, TextPosition};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, MaterializationPlan, NestedInflationAllowance, TempDirCap,
    TrackedFd, TrackedSpillFd, VfsCacheKey, VfsCachePolicy, VfsMount, VfsMountContext,
    VfsResourceTracker, VfsSlice, VfsSliceCache, normalize_entry_path, normalize_vfs_path,
    split_vfs_chain,
};

// --- Test 1: All 20 `.zed` Modules Parse, Format Idempotently, Check & Merge ---

#[test]
fn r9_codecs_vfs_all_modules_parse_format_check_and_merge_cleanly() -> TestRes {
    assert_eq!(ALL_RT_ZED_MODULES.len(), 20);
    let private_unix = ["/", "home", "/"].concat();
    let private_mac = ["/", "Users", "/"].concat();
    for rel in ALL_RT_ZED_MODULES {
        let src = load_rt_zed(rel)?;
        assert!(!src.contains(&private_unix), "private unix path in `{rel}`");
        assert!(!src.contains(&private_mac), "private mac path in `{rel}`");
        if STANDALONE_RT_MODULES.contains(rel) {
            verify_zed_source_clean(rel, &src, true)?;
        } else {
            verify_zed_parse_and_format(rel, &src, true)?;
        }
    }
    let merged = load_merged(ALL_RT_ZED_MODULES, "main() -> int = 0;")?;
    verify_zed_source_clean("r9_codecs_vfs_unified_merge", &merged, false)?;
    Ok(())
}

// --- Test 2: Full 4-Way Parity + Stripped AOT ELF Audit (< 1 MB, 0 Leaks) ---

#[test]
fn r9_codecs_vfs_four_way_parity_and_stripped_aot_elf_audit() -> TestRes {
    for &(tag, rel, expr) in STANDALONE_4WAY_CASES {
        let src = format!("{}\nmain() -> int = {expr};\n", load_rt_zed(rel)?);
        assert_4way_and_elf_audit(tag, &src, "int:42", true)?;
    }
    for &(tag, rels, expr) in COMPOSED_4WAY_1MB_CASES {
        let src = load_merged(rels, &format!("main() -> int = {expr};"))?;
        assert_4way_and_elf_audit(tag, &src, "int:42", true)?;
    }
    let wrap_src = load_merged(
        ARCHIVE_ZED_MODULES,
        "main() -> int = arc_wrap_self_check();",
    )?;
    assert_4way_and_elf_audit("r9_arc_wrap_composed_4way", &wrap_src, "int:42", false)?;
    let unified = load_merged(ALL_RT_ZED_MODULES, UNIFIED_WORKFLOW_DRIVER)?;
    let jit = CompiledJit::compile("r9_codecs_vfs_unified_jit", &unified)?;
    let mut ctx = fresh_ctx();
    assert_eq!(jit.call_int("main", &mut ctx, &[])?, 42);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

// --- Test 3: Live Rust-vs-Zed 3-Mode Postel TSV Differential Parity ---

fn text_err_pos(err: &TextCodecError) -> TextPosition {
    match err {
        TextCodecError::BadEncoding { pos, .. }
        | TextCodecError::MalformedCsv { pos, .. }
        | TextCodecError::InvalidEscape { pos, .. }
        | TextCodecError::BudgetExceeded { pos, .. } => *pos,
        TextCodecError::InvalidConfig { .. } => TextPosition::start(0),
    }
}

fn tsv_mode_to_int(mode: TsvMode) -> i64 {
    match mode {
        TsvMode::IanaStrict => 0,
        TsvMode::IanaEscaped => 1,
        TsvMode::QuotedRfc4180 => 2,
    }
}

fn flatten_rust_tsv_rows(rows: &[TsvRow]) -> Vec<u8> {
    rows.iter()
        .flat_map(|r| r.fields.iter())
        .enumerate()
        .flat_map(|(idx, f)| {
            let mut chunk = Vec::new();
            if idx > 0 {
                chunk.push(31);
            }
            chunk.extend_from_slice(f.as_bytes());
            chunk
        })
        .collect()
}

fn check_tsv_decode_case(
    jit: &CompiledJit,
    input: &str,
    mode: TsvMode,
    has_header: bool,
    max_cols: usize,
) -> TestRes {
    let cfg = TsvConfig {
        max_fields: max_cols,
        ..TsvConfig::with_mode(mode)
    };
    let mut rows: Vec<TsvRow> = Vec::new();
    let rust_res = if has_header {
        let schema = CsvHeaderSchema {
            expected_names: &["id", "name"],
        };
        decode_tsv_with_headers(input, &schema, &cfg, 0, None, &mut rows)
    } else {
        decode_tsv(input, &cfg, 0, None, &mut rows)
    };
    let mut ctx = fresh_ctx();
    let w_in = bytes_to_pvec(&mut ctx, input.as_bytes())?;
    let w_mode = OwnedWord::int(tsv_mode_to_int(mode));
    let w_hdr = OwnedWord::bool(has_header);
    let w_mc = OwnedWord::int(max_cols as i64);
    let args = [&w_in, &w_mode, &w_hdr, &w_mc];
    let meta_w = jit
        .jit
        .call_by_name_owned(jit.sym("test_tsv_dec_meta")?, &mut ctx, &args)?;
    let meta = pvec_to_ints(&ctx, &meta_w)?;
    ctx.heap.release(meta_w)?;

    match rust_res {
        Ok(_) => {
            assert_eq!(meta[0], 0, "Zed errored where Rust ok on `{input:?}`");
            assert_eq!(meta[4] as usize, rows.len(), "row count on `{input:?}`");
            let zed_flat = jit.call_bytes("test_tsv_dec_flat_fields", &mut ctx, &args)?;
            assert_eq!(zed_flat, flatten_rust_tsv_rows(&rows), "on `{input:?}`");
        }
        Err(err) => {
            let pos = text_err_pos(&err);
            assert_ne!(meta[0], 0, "Zed ok where Rust erred `{err:?}`");
            assert_eq!(
                (meta[1] as u64, meta[2] as u64, meta[3] as u64),
                (pos.byte_offset, pos.line, pos.col),
                "position mismatch for `{err:?}` on `{input:?}`"
            );
        }
    }
    ctx.heap.release(w_in)?;
    assert_eq!(ctx.heap.live_objects(), 0, "TSV JIT leaked RtHeap");
    Ok(())
}

fn check_tsv_encode_cases(jit: &CompiledJit) -> TestRes {
    let encode_cases: &[(&[&str], TsvMode, bool)] = &[
        (&["alpha", "βγ", "42"], TsvMode::IanaStrict, false),
        (&["a\tb", "c\nd", "e\\f\rg"], TsvMode::IanaEscaped, false),
        (
            &["a\tb", "say \"hi\"", "line1\nline2"],
            TsvMode::QuotedRfc4180,
            true,
        ),
        (&["bad\tstrict"], TsvMode::IanaStrict, false),
        (&["bad\nstrict"], TsvMode::IanaStrict, false),
    ];
    for &(fields, mode, crlf) in encode_cases {
        let cfg = TsvConfig {
            newline: if crlf {
                NewlineMode::Crlf
            } else {
                NewlineMode::Lf
            },
            ..TsvConfig::with_mode(mode)
        };
        let mut r_out = String::new();
        let r_res = encode_tsv_row(fields, &cfg, &mut r_out);
        let mut ctx = fresh_ctx();
        let f_slices: Vec<&[u8]> = fields.iter().map(|s| s.as_bytes()).collect();
        let w_f = vec_bytes_to_pvec(&mut ctx, &f_slices)?;
        let (z_err, zb) = call_err_bytes_tuple(
            jit,
            "test_tsv_enc",
            &mut ctx,
            &[
                &w_f,
                &OwnedWord::int(tsv_mode_to_int(mode)),
                &OwnedWord::bool(crlf),
            ],
        )?;
        ctx.heap.release(w_f)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        match r_res {
            Ok(()) => assert_eq!((z_err, zb.as_slice()), (0, r_out.as_bytes())),
            Err(_) => assert_ne!(z_err, 0),
        }
    }
    Ok(())
}

#[test]
fn r9_tsv_live_differential_parity_against_rust_zed_rt() -> TestRes {
    let src = format!(
        "{}\n{TSV_TEST_DRIVER}\n",
        load_rt_zed("zed/bootstrap_full/rt/codec_text_tsv.zed")?
    );
    let jit = CompiledJit::compile("r9_tsv_diff", &src)?;
    check_tsv_encode_cases(&jit)?;

    let decode_cases: &[(&str, TsvMode, bool, usize)] = &[
        ("", TsvMode::IanaStrict, false, 16),
        ("\n", TsvMode::IanaStrict, false, 16),
        (
            "\u{feff}a\tb\r\nc\td\re\tf\n",
            TsvMode::IanaStrict,
            false,
            16,
        ),
        ("αβγ\t日本語\t🚀\n", TsvMode::IanaStrict, false, 16),
        ("k\ta\\tb\\nc\\\\d\\r\n", TsvMode::IanaEscaped, false, 16),
        ("α\tbad\\xesc\n", TsvMode::IanaEscaped, false, 16),
        ("α\tdangling\\", TsvMode::IanaEscaped, false, 16),
        (
            "\"a\tb\"\t\"say \"\"ok\"\"\"\r\n",
            TsvMode::QuotedRfc4180,
            false,
            16,
        ),
        ("α\t\"unterminated", TsvMode::QuotedRfc4180, false, 16),
        ("α\t\"ok\"bad\n", TsvMode::QuotedRfc4180, false, 16),
        (
            "id\tname\n1\tada\n2\tgrace\n",
            TsvMode::IanaStrict,
            true,
            16,
        ),
        ("id\tname\n1\tada\textra\n", TsvMode::IanaStrict, true, 16),
        ("id\tname\n1\n", TsvMode::IanaStrict, true, 16),
        ("a\tb\tc\td\n", TsvMode::IanaStrict, false, 3),
    ];
    for &(inp, mode, has_hdr, max_cols) in decode_cases {
        check_tsv_decode_case(&jit, inp, mode, has_hdr, max_cols)?;
    }
    Ok(())
}

// --- Test 4: Live Rust-vs-Zed Archive Compression & Container Wire Parity ---

fn verify_checksums_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    sample: &[u8],
    w_sample: &OwnedWord,
) -> TestRes {
    assert_eq!(
        jit.call_int("arc_cd_crc32_ieee", ctx, &[w_sample])? as u32,
        crc32_ieee(sample)
    );
    assert_eq!(
        jit.call_int("arc_bz_crc32", ctx, &[w_sample])? as u32,
        crc32_bzip2(sample)
    );
    let sym_c64 = jit.sym("test_crc64_pair")?;
    let c64_w = jit.jit.call_by_name_owned(sym_c64, ctx, &[w_sample])?;
    let c64_t = ctx.heap.inspect_tuple_items(c64_w.as_ref(&ctx.heap)?)?;
    let z_c64 =
        ((c64_t[1].as_int().ok_or("hi")? as u64) << 32) | (c64_t[0].as_int().ok_or("lo")? as u64);
    ctx.heap.release(c64_w)?;
    assert_eq!(z_c64, crc64_xz(sample));

    let sym_fnv = jit.sym("test_fnv_pair")?;
    let fnv_w = jit.jit.call_by_name_owned(sym_fnv, ctx, &[w_sample])?;
    let fnv_t = ctx.heap.inspect_tuple_items(fnv_w.as_ref(&ctx.heap)?)?;
    let z_fnv =
        ((fnv_t[1].as_int().ok_or("hi")? as u64) << 32) | (fnv_t[0].as_int().ok_or("lo")? as u64);
    ctx.heap.release(fnv_w)?;
    assert_eq!(z_fnv, fnv1a_64_str(std::str::from_utf8(sample)?));
    Ok(())
}

fn verify_gzip_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    sample: &[u8],
    w_sample: &OwnedWord,
) -> TestRes {
    let lim = ArchiveLimits::default();
    let r_gz = gzip_encode(sample);
    let w_rgz = bytes_to_pvec(ctx, &r_gz)?;
    let (e_gz, d_gz) = call_err_bytes_tuple(
        jit,
        "test_gzip_dec_pair",
        ctx,
        &[&w_rgz, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    assert_eq!((e_gz, d_gz), (0, sample.to_vec()));
    let z_gz = jit.call_bytes("arc_cd_gzip_encode", ctx, &[w_sample])?;
    assert_eq!(gzip_decode(&z_gz, &lim)?, sample);
    let mut multi_gz = r_gz.clone();
    multi_gz.extend_from_slice(&z_gz);
    let w_mgz = bytes_to_pvec(ctx, &multi_gz)?;
    let (e_mgz, d_mgz) = call_err_bytes_tuple(
        jit,
        "test_gzip_dec_pair",
        ctx,
        &[&w_mgz, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    assert_eq!((e_mgz, d_mgz), (0, [sample, sample].concat()));
    let mut bad_gz = r_gz;
    if let Some(last) = bad_gz.last_mut() {
        *last ^= 0xff;
    }
    let w_bgz = bytes_to_pvec(ctx, &bad_gz)?;
    let (e_bgz, _) = call_err_bytes_tuple(
        jit,
        "test_gzip_dec_pair",
        ctx,
        &[&w_bgz, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    assert!(e_bgz != 0 && gzip_decode(&bad_gz, &lim).is_err());

    let bomb = gzip_encode(&vec![0u8; 32768]);
    let slim = ArchiveLimits {
        max_uncompressed_bytes: 65536,
        max_entry_count: 16,
        max_compression_ratio: 20,
    };
    assert!(gzip_decode(&bomb, &slim).is_err());
    let w_bomb = bytes_to_pvec(ctx, &bomb)?;
    let (e_bomb, _) = call_err_bytes_tuple(
        jit,
        "test_gzip_dec_pair",
        ctx,
        &[&w_bomb, &OwnedWord::int(65536), &OwnedWord::int(20)],
    )?;
    assert_ne!(e_bomb, 0, "Zed gzip must reject zip-bomb expansion ratio");
    for w in [w_rgz, w_mgz, w_bgz, w_bomb] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn verify_stream_codecs_parity(jit: &CompiledJit) -> TestRes {
    let lim = ArchiveLimits::default();
    let sample = b"Zed self-hosted codecs parity! aaaaaaaa bbbbbbbb 0123456789\n";
    let mut ctx = fresh_ctx();
    let w_sample = bytes_to_pvec(&mut ctx, sample)?;
    verify_checksums_parity(jit, &mut ctx, sample, &w_sample)?;
    verify_gzip_parity(jit, &mut ctx, sample, &w_sample)?;

    let w_rbz = bytes_to_pvec(&mut ctx, &bzip2_encode(sample))?;
    let (e_bz, d_bz) = call_err_bytes_tuple(
        jit,
        "test_bz_dec_pair",
        &mut ctx,
        &[&w_rbz, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    assert_eq!((e_bz, d_bz), (0, sample.to_vec()));
    assert_eq!(
        bzip2_decode(
            &jit.call_bytes("arc_bze_encode", &mut ctx, &[&w_sample])?,
            &lim
        )?,
        sample
    );

    let w_rxz = bytes_to_pvec(&mut ctx, &xz_encode(sample))?;
    let (e_xz, d_xz) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        &mut ctx,
        &[&w_rxz, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    assert_eq!((e_xz, d_xz), (0, sample.to_vec()));
    assert_eq!(
        xz_decode(
            &jit.call_bytes("arc_xz_encode", &mut ctx, &[&w_sample])?,
            &lim
        )?,
        sample
    );

    for w in [w_sample, w_rbz, w_rxz] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

struct ArchiveArgs<'a> {
    w_p: &'a OwnedWord,
    w_k: &'a OwnedWord,
    w_d: &'a OwnedWord,
}

fn verify_tar_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    entries: &[ArchiveEntry],
    args: &ArchiveArgs<'_>,
    expected_flat: &[u8],
) -> TestRes {
    let lim = ArchiveLimits::default();
    let r_tar = tar_encode(entries)?;
    let (e_te, z_tar) =
        call_err_bytes_tuple(jit, "arc_tar_encode", ctx, &[args.w_p, args.w_k, args.w_d])?;
    assert_eq!((e_te, z_tar), (0, r_tar.clone()));
    for wrapped in [
        r_tar.clone(),
        gzip_encode(&r_tar),
        bzip2_encode(&r_tar),
        xz_encode(&r_tar),
    ] {
        assert_eq!(tar_decode_auto(&wrapped, &lim)?.len(), entries.len());
        let w_w = bytes_to_pvec(ctx, &wrapped)?;
        let (ez, cz, fz) = call_err_cnt_bytes_triple(
            jit,
            "test_tar_decode_auto",
            ctx,
            &[
                &w_w,
                &OwnedWord::int(262144),
                &OwnedWord::int(64),
                &OwnedWord::int(100),
            ],
        )?;
        ctx.heap.release(w_w)?;
        assert_eq!(
            (ez, cz as usize, fz.as_slice()),
            (0, entries.len(), expected_flat)
        );
    }
    assert!(tar_decode_raw(&r_tar[..520], &lim).is_err());
    let w_tt = bytes_to_pvec(ctx, &r_tar[..520])?;
    let (e_tt, _, _) = call_err_cnt_bytes_triple(
        jit,
        "test_tar_decode_auto",
        ctx,
        &[
            &w_tt,
            &OwnedWord::int(262144),
            &OwnedWord::int(64),
            &OwnedWord::int(100),
        ],
    )?;
    ctx.heap.release(w_tt)?;
    assert_ne!(e_tt, 0);
    Ok(())
}

fn verify_tar_zip_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    entries: &[ArchiveEntry],
    args: &ArchiveArgs<'_>,
    expected_flat: &[u8],
) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    verify_tar_parity(jit, ctx, entries, args, expected_flat)?;
    let lim = ArchiveLimits::default();
    let r_zip_s = zip_encode(entries, ZipMethod::Stored)?;
    let (e_zs, z_zip_s) = call_err_bytes_tuple(
        jit,
        "arc_zip_encode_stored",
        ctx,
        &[args.w_p, args.w_k, args.w_d],
    )?;
    assert_eq!((e_zs, z_zip_s), (0, r_zip_s.clone()));
    let w_rzd = bytes_to_pvec(ctx, &zip_encode(entries, ZipMethod::Deflate)?)?;
    let (e_zdf, c_zdf, f_zdf) = call_err_cnt_bytes_triple(
        jit,
        "test_zip_decode_full",
        ctx,
        &[
            &w_rzd,
            &OwnedWord::int(262144),
            &OwnedWord::int(64),
            &OwnedWord::int(100),
        ],
    )?;
    ctx.heap.release(w_rzd)?;
    assert_eq!(
        (e_zdf, c_zdf as usize, f_zdf.as_slice()),
        (0, entries.len(), expected_flat)
    );
    let (e_zde, z_zip_d) = call_err_bytes_tuple(
        jit,
        "test_zip_encode_deflate",
        ctx,
        &[args.w_p, args.w_k, args.w_d],
    )?;
    assert_eq!(e_zde, 0);
    assert_eq!(zip_decode(&z_zip_d, &lim)?, entries);
    Ok(r_zip_s)
}

fn verify_zipslip_and_index_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    w_p: &OwnedWord,
    r_zip_s: &[u8],
) -> TestRes {
    for bad_path in ["", "../etc/passwd", "/etc/passwd", "C:win", "a\\b", "a\0b"] {
        assert!(normalize_archive_path(bad_path).is_err());
        let wp = bytes_to_pvec(ctx, bad_path.as_bytes())?;
        let rw = jit
            .jit
            .call_by_name_owned(jit.sym("arc_normalize_path")?, ctx, &[&wp])?;
        let has_nz = ctx
            .heap
            .inspect_record_fields(rw.as_ref(&ctx.heap)?)?
            .iter()
            .any(|(_, v)| v.as_int().is_some_and(|n| n != 0));
        ctx.heap.release(rw)?;
        ctx.heap.release(wp)?;
        assert!(has_nz, "ZipSlip `{bad_path:?}` must fail closed");
    }
    let w_gz0 = bytes_to_pvec(ctx, &gzip_encode(b"x"))?;
    assert_eq!(
        jit.call_int("arc_detect_compression", ctx, &[&w_gz0])?,
        if matches!(
            detect_compression(&gzip_encode(b"x")),
            CompressionKind::Gzip
        ) {
            1
        } else {
            -1
        }
    );
    let w_z0 = bytes_to_pvec(ctx, r_zip_s)?;
    assert_eq!(
        jit.call_int("arc_detect_archive", ctx, &[&w_z0])?,
        if matches!(detect_archive(r_zip_s), ArchiveKind::Zip) {
            2
        } else {
            0
        }
    );
    let w_hit = bytes_to_pvec(ctx, b"docs/readme.txt")?;
    let w_miss = bytes_to_pvec(ctx, b"docs/nope.txt")?;
    let idx_w = jit.jit.call_by_name_owned(
        jit.sym("test_arc_index_verify")?,
        ctx,
        &[w_p, &w_hit, &w_miss],
    )?;
    assert_eq!(pvec_to_ints(ctx, &idx_w)?, vec![2, 0, -2]);
    ctx.heap.release(idx_w)?;
    for w in [w_gz0, w_z0, w_hit, w_miss] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn verify_rar_index_security_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    entries: &[ArchiveEntry],
    args: &ArchiveArgs<'_>,
    expected_flat: &[u8],
    r_zip_s: &[u8],
) -> TestRes {
    let lim = ArchiveLimits::default();
    let r_rar5 = rar5_encode(entries, RarMethod::Stored)?;
    let (e_r5, z_rar5) = call_err_bytes_tuple(
        jit,
        "arc_rar5_encode_stored",
        ctx,
        &[args.w_p, args.w_k, args.w_d],
    )?;
    assert_eq!((e_r5, z_rar5), (0, r_rar5.clone()));
    let w_r5 = bytes_to_pvec(ctx, &r_rar5)?;
    let (e_r5d, c_r5d, f_r5d) = call_err_cnt_bytes_triple(
        jit,
        "test_rar_decode_flat",
        ctx,
        &[
            &w_r5,
            &OwnedWord::int(262144),
            &OwnedWord::int(64),
            &OwnedWord::int(100),
        ],
    )?;
    assert_eq!(
        (e_r5d, c_r5d as usize, f_r5d.as_slice()),
        (0, entries.len(), expected_flat)
    );

    let rar4_bytes = build_valid_rar4_stored("docs/r4.txt", b"rar4-stored-ok");
    assert_eq!(rar_decode(&rar4_bytes, &lim)?.len(), 1);
    let w_r4 = bytes_to_pvec(ctx, &rar4_bytes)?;
    let (e_r4d, c_r4d, f_r4d) = call_err_cnt_bytes_triple(
        jit,
        "test_rar_decode_flat",
        ctx,
        &[
            &w_r4,
            &OwnedWord::int(65536),
            &OwnedWord::int(16),
            &OwnedWord::int(100),
        ],
    )?;
    assert_eq!((e_r4d, c_r4d, f_r4d), (0, 1, b"rar4-stored-ok".to_vec()));

    let w_tr5 = bytes_to_pvec(ctx, &r_rar5[..r_rar5.len() - 9])?;
    let (e_tr5, _, _) = call_err_cnt_bytes_triple(
        jit,
        "test_rar_decode_flat",
        ctx,
        &[
            &w_tr5,
            &OwnedWord::int(65536),
            &OwnedWord::int(16),
            &OwnedWord::int(100),
        ],
    )?;
    assert_ne!(e_tr5, 0, "RAR5 missing end-of-archive must fail closed");
    for w in [w_r5, w_r4, w_tr5] {
        ctx.heap.release(w)?;
    }
    verify_zipslip_and_index_parity(jit, ctx, args.w_p, r_zip_s)
}

fn verify_containers_parity(jit: &CompiledJit) -> TestRes {
    let long_path = format!("{}/leaf.txt", "deep_segment".repeat(10));
    let entries = vec![
        ArchiveEntry::dir("docs"),
        ArchiveEntry::file("docs/readme.txt", b"hello archive parity".to_vec()),
        ArchiveEntry::file(long_path, b"pax-long-path-body".to_vec()),
    ];
    let paths_b: Vec<&[u8]> = entries.iter().map(|e| e.path.as_bytes()).collect();
    let kinds_i: Vec<i64> = entries
        .iter()
        .map(|e| if e.kind == EntryKind::Directory { 1 } else { 0 })
        .collect();
    let payloads_b: Vec<&[u8]> = entries.iter().map(|e| e.data.as_slice()).collect();
    let expected_flat: Vec<u8> = entries
        .iter()
        .flat_map(|e| e.data.iter().copied())
        .collect();
    let mut ctx = fresh_ctx();
    let w_p = vec_bytes_to_pvec(&mut ctx, &paths_b)?;
    let w_k = ints_to_pvec(&mut ctx, &kinds_i)?;
    let w_d = vec_bytes_to_pvec(&mut ctx, &payloads_b)?;
    let args = ArchiveArgs {
        w_p: &w_p,
        w_k: &w_k,
        w_d: &w_d,
    };
    let r_zip_s = verify_tar_zip_parity(jit, &mut ctx, &entries, &args, &expected_flat)?;
    verify_rar_index_security_parity(jit, &mut ctx, &entries, &args, &expected_flat, &r_zip_s)?;
    for w in [w_p, w_k, w_d] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_archive_compression_and_containers_live_differential_parity() -> TestRes {
    let src = load_merged(ARCHIVE_ZED_MODULES, ARCHIVE_TEST_DRIVER)?;
    let jit = CompiledJit::compile("r9_archive_diff", &src)?;
    verify_stream_codecs_parity(&jit)?;
    verify_containers_parity(&jit)?;
    let mut ctx = fresh_ctx();
    hardening::verify_xz_multiblock_padding_sha256_and_detect_parity(&jit, &mut ctx)?;
    hardening::verify_signed64_overflow_and_zip_name_cap(&jit, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

// --- Test 5: Live Rust-vs-Zed Perceus VFS Parity ---

fn verify_vfs_paths_and_nested(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    for p in [
        "a/b/c.txt",
        "./a\\b/./c",
        "",
        "../escape",
        "/abs",
        "C:drive",
        "a\0b",
    ] {
        let r_norm = normalize_vfs_path(p);
        let wp = bytes_to_pvec(ctx, p.as_bytes())?;
        let (ze, zb) = call_err_bytes_tuple(jit, "vfs_normalize_path", ctx, &[&wp])?;
        ctx.heap.release(wp)?;
        match r_norm {
            Ok(s) => assert_eq!((ze, zb), (0, s.into_bytes())),
            Err(_) => assert_ne!(ze, 0),
        }
    }
    assert!(normalize_entry_path("").is_err());
    assert_eq!(split_vfs_chain("a.zip!/b.tar!/c.txt")?.len(), 3);
    assert!(split_vfs_chain("a.zip!/!/c.txt").is_err());

    let leaf = b"nested-zero-copy-payload-ok".to_vec();
    let inner_zip = zip_encode(
        &[ArchiveEntry::file("deep/msg.txt", leaf.clone())],
        ZipMethod::Stored,
    )?;
    let inner_tar = tar_encode(&[ArchiveEntry::file("sub/item.txt", leaf.clone())])?;
    let outer_zip = zip_encode(
        &[
            ArchiveEntry::file("inner.zip", inner_zip),
            ArchiveEntry::file("bundle.tar", inner_tar.clone()),
        ],
        ZipMethod::Stored,
    )?;
    let r_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let r_mount = VfsMount::open_slice(VfsSlice::from_bytes(outer_zip.clone()), r_ctx)?;
    let r_ziz = r_mount.resolve_chain("inner.zip!/deep/msg.txt", AccessHint::RandomAccess)?;
    let r_tiz = r_mount.resolve_chain("bundle.tar!/sub/item.txt", AccessHint::RandomAccess)?;
    assert_eq!(r_ziz.read_all(4096)?, leaf);
    assert_eq!(r_tiz.read_all(4096)?, leaf);
    assert_eq!(r_mount.context().tracker.snapshot().bytes_copied_to_mem, 0);

    let w_oz = bytes_to_pvec(ctx, &outer_zip)?;
    for chain in ["inner.zip!/deep/msg.txt", "bundle.tar!/sub/item.txt"] {
        let w_ch = bytes_to_pvec(ctx, chain.as_bytes())?;
        let (ez, hops, bytes) = call_err_cnt_bytes_triple(
            jit,
            "test_vfs_resolve_bytes",
            ctx,
            &[&w_oz, &w_ch, &OwnedWord::int(8)],
        )?;
        ctx.heap.release(w_ch)?;
        assert_eq!((ez, hops, bytes), (0, 2, leaf.clone()));
    }
    let w_tg = bytes_to_pvec(ctx, &gzip_encode(&inner_tar))?;
    let w_tp = bytes_to_pvec(ctx, b"sub/item.txt")?;
    let (e_tg, b_tg) = call_err_bytes_tuple(jit, "test_vfs_tar_gz_open", ctx, &[&w_tg, &w_tp])?;
    assert_eq!((e_tg, b_tg), (0, leaf));
    for w in [w_oz, w_tg, w_tp] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn vfs_policy_case_table<'a>(
    pol_no: &'a VfsCachePolicy,
    pol_cap: &'a VfsCachePolicy,
) -> [(&'a VfsCachePolicy, bool, bool, u64, AccessHint, i64, i64); 5] {
    [
        (
            pol_no,
            false,
            true,
            1_000_000,
            AccessHint::RandomAccess,
            2,
            1,
        ),
        (
            pol_no,
            false,
            false,
            1_000_000,
            AccessHint::SingleSequential,
            0,
            1,
        ),
        (
            pol_no,
            false,
            false,
            1024,
            AccessHint::RepeatedReads { expected_reads: 3 },
            1,
            3,
        ),
        (
            pol_no,
            false,
            false,
            1_000_000,
            AccessHint::NestedContainer,
            3,
            1,
        ),
        (
            pol_cap,
            true,
            false,
            1_000_000,
            AccessHint::RandomAccess,
            2,
            1,
        ),
    ]
}

fn verify_vfs_policy_cases(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    cap: &TempDirCap,
) -> TestRes {
    let pol_no = VfsCachePolicy::default();
    let pol_cap = VfsCachePolicy {
        temp_dir_cap: Some(cap.clone()),
        ..VfsCachePolicy::default()
    };
    for (pol, has_cap, stored, sz, hint, hk, er) in vfs_policy_case_table(&pol_no, &pol_cap) {
        let args = [
            OwnedWord::int(pol.mem_cache_threshold as i64),
            OwnedWord::int(pol.max_spill_bytes as i64),
            OwnedWord::bool(has_cap),
            OwnedWord::bool(stored),
            OwnedWord::int(sz as i64),
            OwnedWord::int(hk),
            OwnedWord::int(er),
        ];
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let pw = jit
            .jit
            .call_by_name_owned(jit.sym("test_vfs_policy")?, ctx, &refs)?;
        let zp = pvec_to_ints(ctx, &pw)?;
        ctx.heap.release(pw)?;
        match pol.decide_materialization("e", stored, sz, hint) {
            Ok(MaterializationPlan::ZeroCopySlice) => assert_eq!(zp, vec![0, 0]),
            Ok(MaterializationPlan::StreamDirect) => assert_eq!(zp, vec![0, 1]),
            Ok(MaterializationPlan::TransientMemCache) => assert_eq!(zp, vec![0, 2]),
            Ok(MaterializationPlan::SpillTempFile) => assert_eq!(zp, vec![0, 3]),
            Err(_) => assert_ne!(zp[0], 0),
        }
    }
    let allow = NestedInflationAllowance::new(InflationBudgetConfig::default());
    assert!(allow.check_declared_ratio(4096, 1).is_ok());
    assert!(allow.check_declared_ratio(100_000, 10).is_err());
    Ok(())
}

fn verify_vfs_policy_lru_and_teardown(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let tmp = TempDirGuard::new("vfs_spill")?;
    let cap = TempDirCap::from_dir(tmp.path())?;
    verify_vfs_policy_cases(jit, ctx, &cap)?;

    let tracker = VfsResourceTracker::new();
    let cache = VfsSliceCache::new(100, 0);
    let parent = VfsSlice::from_bytes(b"p".to_vec());
    for (k, b) in [("k1", 1_u8), ("k2", 2_u8), ("k3", 3_u8)] {
        cache.insert(
            VfsCacheKey::new(&parent, k),
            VfsSlice::from_bytes(vec![b; 50]),
            &tracker,
        );
    }
    assert_eq!(tracker.snapshot().cache_evictions, 1);
    let lru_w = jit
        .jit
        .call_by_name_owned(jit.sym("test_vfs_lru_parity")?, ctx, &[])?;
    assert_eq!(pvec_to_ints(ctx, &lru_w)?, vec![1, 2, 100, 1]);
    ctx.heap.release(lru_w)?;

    let host_file = tmp.path().join("host.bin");
    fs::write(&host_file, b"host-backing")?;
    let fd = TrackedFd::open(&host_file, &tracker, 4)?;
    let spill =
        TrackedSpillFd::create_streaming(&cap, &tracker, 4, 4096, |sink| sink(&vec![7u8; 1024]))?;
    let spill_path = spill.spill_path().to_path_buf();
    let sib = std::sync::Arc::clone(&spill);
    sib.on_error(&zed_rt::vfs::VfsError::OutOfBounds {
        offset: 0,
        len: 1,
        slice_len: 0,
    });
    assert!(!sib.is_closed());
    drop(sib);
    assert_eq!(
        (
            tracker.snapshot().open_fds,
            tracker.snapshot().live_spill_files
        ),
        (2, 1)
    );
    assert!(spill.close_once() && !spill.close_once());
    drop(spill);
    drop(fd);
    assert!(!spill_path.exists());
    let st = tracker.snapshot();
    assert_eq!(
        (st.open_fds, st.live_spill_files, st.live_spill_bytes),
        (0, 0, 0)
    );

    let td_w = jit
        .jit
        .call_by_name_owned(jit.sym("test_vfs_perceus_teardown")?, ctx, &[])?;
    assert_eq!(pvec_to_ints(ctx, &td_w)?, vec![2, 1, 0, 0, 0, 2, 2, 0]);
    ctx.heap.release(td_w)?;
    Ok(())
}

#[test]
fn r9_vfs_zero_copy_nested_cache_and_perceus_teardown_parity() -> TestRes {
    let src = load_merged(VFS_ZED_MODULES, VFS_TEST_DRIVER)?;
    let jit = CompiledJit::compile("r9_vfs_diff", &src)?;
    let mut ctx = fresh_ctx();
    verify_vfs_paths_and_nested(&jit, &mut ctx)?;
    verify_vfs_policy_lru_and_teardown(&jit, &mut ctx)?;
    vfs_hardening::verify_lru_touch_dup_and_large_parity(&jit, &mut ctx)?;
    vfs_hardening::verify_vfs_tar_pax_gnu_and_zip_hardening_parity(&jit, &mut ctx)?;
    vfs_hardening::verify_vfs_overflow_guards(&jit, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
