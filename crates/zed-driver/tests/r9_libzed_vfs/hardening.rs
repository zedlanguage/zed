#![forbid(unsafe_code)]
//! Adversarial Round-2 hardening regressions covering RAR5 fail-closed parsing,
//! stored ZIP size consistency, LFH/CD spoofing, 512-byte TAR checksum sniffing,
//! benign `./` root directory parity, spill-FD accounting, heap sift-up, and
//! negative resource spill-byte rejection.

use std::error::Error;

use super::fixtures::{
    ZipBuildEntry, build_rar5_block, build_stored_rar5_archive, build_tar_archive,
    build_zip_archive, crc32_ieee_host, push_vint,
};
use super::{JitHost, TestRes, alloc_byte_array, release_all};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, VfsCachePolicy, VfsMount, VfsMountContext, VfsSlice,
};
use zed_rt::{OwnedWord, RtContext, Word};

fn rar5_head() -> Vec<u8> {
    vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00]
}

fn call_rar5_code(host: &JitHost, rt: &mut RtContext, raw: &[u8]) -> Result<i64, Box<dyn Error>> {
    let w = alloc_byte_array(rt, raw)?;
    let code = host.call_int("jit_vfs_mount_rar5_code", &[&w], rt)?;
    rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    Ok(code)
}

fn build_rar5_custom_file(
    hflags: u64,
    fflags: u64,
    data_sz: u64,
    unp_sz: u64,
    comp_info: u64,
    payload: &[u8],
    include_eoa: bool,
) -> Vec<u8> {
    let mut out = rar5_head();
    out.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    let mut frest = Vec::new();
    push_vint(&mut frest, data_sz);
    push_vint(&mut frest, fflags);
    push_vint(&mut frest, unp_sz);
    push_vint(&mut frest, 0);
    if (fflags & 4) != 0 {
        frest.extend_from_slice(&crc32_ieee_host(payload).to_le_bytes());
    }
    push_vint(&mut frest, comp_info);
    push_vint(&mut frest, 0);
    push_vint(&mut frest, 5);
    frest.extend_from_slice(b"a.txt");
    out.extend_from_slice(&build_rar5_block(2, hflags, &frest));
    out.extend_from_slice(payload);
    if include_eoa {
        out.extend_from_slice(&build_rar5_block(5, 0, &[0]));
    }
    out
}

fn verify_p0_1_rar5_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    // 1. Direct vfs_mount_rar5 on 0..8-byte garbage must return #badRar (1).
    for garbage in [&b""[..], &b"Rar!"[..], &b"01234567"[..]] {
        assert_eq!(call_rar5_code(host, rt, garbage)?, 1, "garbage magic");
    }

    // 2. Truncated RAR5 missing End-of-Archive block (ht == 5) -> #badRar (1).
    let no_eoa = build_rar5_custom_file(0x02, 0x04, 3, 3, 0, b"abc", false);
    assert_eq!(call_rar5_code(host, rt, &no_eoa)?, 1, "missing EOA");

    // 3. Stored RAR5 with data_sz != unp_sz -> #badRar (1).
    let stored_mismatch = build_rar5_custom_file(0x02, 0x04, 3, 10, 0, b"abc", true);
    assert_eq!(
        call_rar5_code(host, rt, &stored_mismatch)?,
        1,
        "stored size mismatch"
    );

    // 4. Truncated mtime (fflags & 2) & fcrc (fflags & 4) -> #badRar (1).
    let mut trunc_mt = rar5_head();
    trunc_mt.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    trunc_mt.extend_from_slice(&build_rar5_block(2, 0x02, &[0, 0x02, 0, 0, 0xAA]));
    assert_eq!(call_rar5_code(host, rt, &trunc_mt)?, 1, "truncated mtime");

    let mut trunc_crc = rar5_head();
    trunc_crc.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    trunc_crc.extend_from_slice(&build_rar5_block(2, 0x02, &[0, 0x04, 0, 0, 0xBB, 0xCC]));
    assert_eq!(call_rar5_code(host, rt, &trunc_crc)?, 1, "truncated fcrc");

    // 5. Main block split-volume (hflags & 24), solid/volume (archive_flags & 5), encrypted extra.
    let mut split_main = rar5_head();
    split_main.extend_from_slice(&build_rar5_block(1, 0x08, &[0]));
    split_main.extend_from_slice(&build_rar5_block(5, 0, &[0]));
    assert_eq!(
        call_rar5_code(host, rt, &split_main)?,
        3,
        "split main header"
    );

    let mut solid_main = rar5_head();
    solid_main.extend_from_slice(&build_rar5_block(1, 0, &[0x04]));
    solid_main.extend_from_slice(&build_rar5_block(5, 0, &[0]));
    assert_eq!(
        call_rar5_code(host, rt, &solid_main)?,
        3,
        "solid main header"
    );

    let mut enc_main = rar5_head();
    // hflags=0x01 (extra area present), extra_sz=2, archive_flags=0, extra rec=[len=1, type=1(crypt)]
    enc_main.extend_from_slice(&build_rar5_block(1, 0x01, &[2, 0, 1, 1]));
    enc_main.extend_from_slice(&build_rar5_block(5, 0, &[0]));
    assert_eq!(
        call_rar5_code(host, rt, &enc_main)?,
        2,
        "encrypted extra main"
    );

    // 6. Compressed RAR5 whose LZSS block outputs fewer bytes than declared uncomp_size -> fails closed.
    // Minimal RAR5 stored LZSS block: block_flags=0x40 (last, 1-byte size), cksum=0x5A^0x40^0x01, sz=1, body='Z'
    let lzss_one = [0x40u8, 0x5A ^ 0x40 ^ 0x01, 0x01, b'Z'];
    let comp_mismatch = build_rar5_custom_file(0x02, 0x00, 4, 9, 1 << 7, &lzss_one, true);
    let wr = alloc_byte_array(rt, &comp_mismatch)?;
    let wc = alloc_byte_array(rt, b"a.txt")?;
    let wh = OwnedWord::from_scalar(Word::int(0))?;
    let res = host.call_ints("jit_vfs_resolve_bytes", &[&wr, &wc, &wh], rt)?;
    release_all(rt, vec![wr, wc, wh])?;
    assert_eq!(res, vec![261], "compressed RAR5 unpacked size mismatch");

    // Sanity: valid stored RAR5 succeeds with 1 entry (code 101).
    let ok_rar = build_stored_rar5_archive(b"ok.txt", b"hello");
    assert_eq!(call_rar5_code(host, rt, &ok_rar)?, 101);
    Ok(())
}

fn verify_p0_2_zip_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let wh = OwnedWord::from_scalar(Word::int(0))?;

    // 1. Stored ZIP with comp_size != uncomp_size rejected by BOTH Rust VFS & libzed.
    let bad_stored = build_zip_archive(&[ZipBuildEntry {
        name: b"a.txt",
        data: b"abc",
        uncomp_len: Some(9),
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    assert!(
        VfsMount::open_slice(VfsSlice::from_bytes(bad_stored.clone()), ctx)
            .and_then(|m| m.resolve_chain("a.txt", AccessHint::SingleSequential))
            .is_err(),
        "Rust VFS must reject stored ZIP size mismatch"
    );
    let wr = alloc_byte_array(rt, &bad_stored)?;
    let wc = alloc_byte_array(rt, b"a.txt")?;
    assert_eq!(
        host.call_ints("jit_vfs_resolve_bytes", &[&wr, &wc, &wh], rt)?,
        vec![261],
        "libzed must reject stored ZIP size mismatch"
    );
    release_all(rt, vec![wr])?;

    // 2. LFH vs CD method spoof (tamper LFH method byte at offset 8 from 0 -> 8).
    let mut spoof_m = build_zip_archive(&[ZipBuildEntry {
        name: b"a.txt",
        data: b"abc",
        uncomp_len: None,
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    spoof_m[8] = 8;
    let wm = alloc_byte_array(rt, &spoof_m)?;
    assert_eq!(
        host.call_ints("jit_vfs_resolve_bytes", &[&wm, &wc, &wh], rt)?,
        vec![261],
        "LFH method spoof must fail closed"
    );
    release_all(rt, vec![wm])?;

    // 3. LFH vs CD size spoof (tamper LFH comp_size at offset 18 from 3 -> 1).
    let mut spoof_s = build_zip_archive(&[ZipBuildEntry {
        name: b"a.txt",
        data: b"abc",
        uncomp_len: None,
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    spoof_s[18] = 1;
    let ws = alloc_byte_array(rt, &spoof_s)?;
    assert_eq!(
        host.call_ints("jit_vfs_resolve_bytes", &[&ws, &wc, &wh], rt)?,
        vec![261],
        "LFH size spoof must fail closed"
    );
    release_all(rt, vec![ws, wc, wh])
}

fn verify_p0_2_tar_and_dot_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let wh = OwnedWord::from_scalar(Word::int(0))?;

    // 4. TAR sniffer rejects < 512 B ustar spoof AND invalid-checksum 512 B block (lockstep with Rust).
    let mut short_ustar = vec![0u8; 264];
    short_ustar[257..262].copy_from_slice(b"ustar");
    let mut bad_csum_tar = vec![0u8; 512];
    bad_csum_tar[0] = b'x';
    bad_csum_tar[257..262].copy_from_slice(b"ustar");
    for (tag, raw) in [
        ("short_ustar", &short_ustar),
        ("bad_csum_tar", &bad_csum_tar),
    ] {
        let ctx_t =
            VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
        assert!(
            VfsMount::open_slice(VfsSlice::from_bytes(raw.clone()), ctx_t).is_err(),
            "{tag}: Rust VFS must reject"
        );
        let wt = alloc_byte_array(rt, raw)?;
        assert_eq!(
            host.call_int("jit_vfs_sniff", &[&wt], rt)?,
            0,
            "{tag}: sniffer must return VFS_FMT_UNKNOWN (0)"
        );
        release_all(rt, vec![wt])?;
    }

    // 5. Benign "./" root directory entry in BOTH TAR and ZIP cleanly skipped (lockstep with Rust).
    let tar_dot = build_tar_archive(&[(b"./", b""), (b"dir/ok.txt", b"payload")]);
    let zip_dot = build_zip_archive(&[
        ZipBuildEntry {
            name: b"./",
            data: b"",
            uncomp_len: None,
            flags: 0,
            method: 0,
            crc_override: None,
        },
        ZipBuildEntry {
            name: b"dir/ok.txt",
            data: b"payload",
            uncomp_len: None,
            flags: 0,
            method: 0,
            crc_override: None,
        },
    ]);
    let expected: Vec<i64> = b"payload".iter().map(|&b| i64::from(b)).collect();
    for (tag, raw) in [("tar_dot_root", &tar_dot), ("zip_dot_root", &zip_dot)] {
        let ctx_d =
            VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
        let m = VfsMount::open_slice(VfsSlice::from_bytes(raw.clone()), ctx_d)?;
        let rb = m
            .resolve_chain("dir/ok.txt", AccessHint::SingleSequential)?
            .read_all(4096)?;
        assert_eq!(rb, b"payload", "{tag}: Rust mount failed");
        let w_raw = alloc_byte_array(rt, raw)?;
        let w_ch = alloc_byte_array(rt, b"dir/ok.txt")?;
        let zb = host.call_ints("jit_vfs_resolve_bytes", &[&w_raw, &w_ch, &wh], rt)?;
        release_all(rt, vec![w_raw, w_ch])?;
        assert_eq!(zb, expected, "{tag}: libzed must skip benign ./ root dir");
    }
    release_all(rt, vec![wh])
}

fn verify_rar_and_negative_containers(
    host: &JitHost,
    rt: &mut RtContext,
    payload: &[u8],
) -> TestRes {
    let w_h0 = OwnedWord::from_scalar(Word::int(0))?;
    let rar_raw = build_stored_rar5_archive(b"hello.txt", payload);
    let w_rar = alloc_byte_array(rt, &rar_raw)?;
    let w_rc = alloc_byte_array(rt, b"hello.txt")?;
    let rar_out = host.call_ints("jit_vfs_resolve_bytes", &[&w_rar, &w_rc, &w_h0], rt)?;
    release_all(rt, vec![w_rar, w_rc])?;
    assert_eq!(
        rar_out,
        payload.iter().map(|&b| i64::from(b)).collect::<Vec<_>>()
    );

    let deflate_abc = [0x01u8, 0x03, 0x00, 0xFC, 0xFF, b'a', b'b', b'c'];
    let bad_crc_zip = build_zip_archive(&[ZipBuildEntry {
        name: b"tampered.txt",
        data: &deflate_abc,
        uncomp_len: Some(3),
        flags: 0,
        method: 8,
        crc_override: Some(0xDEAD_BEEF),
    }]);
    let enc_zip = build_zip_archive(&[ZipBuildEntry {
        name: b"secret.txt",
        data: b"abc",
        uncomp_len: None,
        flags: 0x0001,
        method: 0,
        crc_override: None,
    }]);
    let trav_zip = build_zip_archive(&[ZipBuildEntry {
        name: b"../escape.txt",
        data: b"abc",
        uncomp_len: None,
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    for (tag, raw, ch, exp_sentinel) in [
        ("corrupt_crc", &bad_crc_zip, "tampered.txt", 258i64),
        ("encrypted_zip", &enc_zip, "secret.txt", 259i64),
        ("traversal_zip", &trav_zip, "escape.txt", 256i64),
    ] {
        let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
        let rust_err = VfsMount::open_slice(VfsSlice::from_bytes(raw.clone()), ctx)
            .and_then(|m| m.resolve_chain(ch, AccessHint::SingleSequential));
        assert!(rust_err.is_err(), "{tag}: Rust VFS must reject");
        let wr = alloc_byte_array(rt, raw)?;
        let wc = alloc_byte_array(rt, ch.as_bytes())?;
        let zed_err = host.call_ints("jit_vfs_resolve_bytes", &[&wr, &wc, &w_h0], rt)?;
        release_all(rt, vec![wr, wc])?;
        assert_eq!(
            zed_err,
            vec![exp_sentinel],
            "{tag}: libzed fail-closed code"
        );
    }
    rt.heap.release(w_h0).map_err(|e| format!("{e:?}"))?;
    Ok(())
}

pub(crate) fn run_all_p0_hardening_regressions(
    host: &JitHost,
    rt: &mut RtContext,
    payload: &[u8],
) -> TestRes {
    verify_rar_and_negative_containers(host, rt, payload)?;
    verify_p0_1_rar5_hardening(host, rt)?;
    verify_p0_2_zip_hardening(host, rt)?;
    verify_p0_2_tar_and_dot_hardening(host, rt)?;
    let p03_mask = host.call_int("jit_vfs_p0_3_guards", &[], rt)?;
    assert_eq!(
        p03_mask, 15,
        "all 4 P0-3 guards (spill leak, heap sift-up, eff_max_spill, negative spill_bytes) must pass"
    );
    Ok(())
}
