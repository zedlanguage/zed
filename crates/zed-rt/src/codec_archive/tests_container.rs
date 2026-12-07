//! Whitebox unit tests for `tar`, `zip`, `rar`, and `rar5_lzss` internals,
//! ZIP64 extra fields, truncation resilience, and error branches.

#![forbid(unsafe_code)]

use super::ArchiveEntry;
use super::crc::crc32_ieee;
use super::limits::{ArchiveError, ArchiveLimits};
use super::rar::{
    RAR4_MAGIC, RAR5_MAGIC, RarMethod, parse_rar5_file_entry, rar_decode, rar5_encode,
    rar5_extra_has_encryption, read_vint, write_vint,
};
use super::rar5_lzss::{
    RarBitWriter, RarBits, RarHuff, copy_match, rar5_decompress_lzss, rar5_len_bonus,
};
use super::tar::{
    parse_gnu_longname, parse_pax_records, parse_tar_number, read_cstr, resolve_tar_name,
};
use super::zip::{ZipMethod, checked_zip_u32, zip_decode, zip_encode};

fn build_zip64(name: &str, body: &[u8]) -> Vec<u8> {
    let (crc, bl, nl) = (crc32_ieee(body), body.len() as u32, name.len() as u16);
    let mut o = vec![0x50, 0x4b, 3, 4, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for w in [crc, bl, bl] {
        o.extend_from_slice(&w.to_le_bytes());
    }
    o.extend_from_slice(&nl.to_le_bytes());
    o.extend_from_slice(&[0, 0]);
    o.extend_from_slice(name.as_bytes());
    o.extend_from_slice(body);
    let cd_off = o.len() as u64;
    let mut ex = vec![0x55, 0x54, 0, 0, 1, 0, 24, 0]; // non-ZIP64 tag + ZIP64 tag
    for v in [body.len() as u64, body.len() as u64, 0_u64] {
        ex.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&[0x50, 0x4b, 1, 2, 45, 3, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    o.extend_from_slice(&crc.to_le_bytes());
    o.extend_from_slice(&[0xff; 8]);
    o.extend_from_slice(&nl.to_le_bytes());
    o.extend_from_slice(&(ex.len() as u16).to_le_bytes());
    o.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
    o.extend_from_slice(name.as_bytes());
    o.extend_from_slice(&ex);
    let (cd_sz, z64_off) = (o.len() as u64 - cd_off, o.len() as u64);
    o.extend_from_slice(&[
        0x50, 0x4b, 6, 6, 44, 0, 0, 0, 0, 0, 0, 0, 45, 3, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    for v in [1_u64, 1, cd_sz, cd_off] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&[0x50, 0x4b, 6, 7, 0, 0, 0, 0]);
    o.extend_from_slice(&z64_off.to_le_bytes());
    o.extend_from_slice(&[
        1, 0, 0, 0, 0x50, 0x4b, 5, 6, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0, 0,
    ]);
    o
}

#[test]
fn tar_internal_numeric_pax_and_prefix_paths() {
    assert_eq!(parse_tar_number(&[0; 12], 0), Ok(0));
    assert_eq!(
        parse_tar_number(&[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], 0),
        Ok(258)
    );
    assert!(parse_tar_number(&[0x7f, 0xff], 0).is_err());
    assert!(parse_tar_number(b"999\0", 0).is_err());
    assert!(read_cstr(&[0xff, 0xfe], 0).is_err());
    assert!(parse_gnu_longname(&[0xff, 0xfe], 0).is_err());
    let (mut p, mut s) = (None, None);
    for rec in [
        &b"nospace"[..],
        &[0xff, b' ', b'x'],
        b"abc x=1\n",
        b"0 x=1\n",
        b"99 x=1\n",
        b"6 x=1!",
        &[b'6', b' ', 0xff, b'=', b'1', b'\n'],
        b"6 noeq\n",
        b"12 size=bad\n",
    ] {
        assert!(parse_pax_records(rec, 0, &mut p, &mut s).is_err());
    }
    assert_eq!(
        parse_pax_records(b"9 size=7\n12 path=a/b\n11 mtime=1\n", 0, &mut p, &mut s),
        Ok(())
    );
    assert_eq!((p.as_deref(), s), (Some("a/b"), Some(7)));
    let mut th = [0_u8; 512];
    th[..4].copy_from_slice(b"f.tx");
    th[257..263].copy_from_slice(b"ustar\0");
    th[345..348].copy_from_slice(b"pre");
    assert_eq!(
        resolve_tar_name(&th, 0, &mut None, &mut None).as_deref(),
        Ok("pre/f.tx")
    );
}

#[test]
fn zip64_deflate_limits_and_error_paths() {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        ..lim
    };
    let z64 = build_zip64("z64/a.txt", b"z64-ok");
    assert_eq!(
        zip_decode(&z64, &lim).map(|v| v[0].data.clone()),
        Ok(b"z64-ok".to_vec())
    );
    assert!(zip_decode(&z64, &tiny).is_err());
    let loc = z64.len() - 42;
    let (mut bz, mut bz2) = (z64.clone(), z64);
    (bz[loc + 8], bz[loc + 15]) = (0xff, 0x7f);
    bz2[loc - 56] ^= 0xff;
    for bad in [&[0_u8; 10][..], &[0; 30], &bz, &bz2] {
        assert!(zip_decode(bad, &lim).is_err());
    }
    assert!(
        zip_encode(
            &[ArchiveEntry::file("../x", b"a".to_vec())],
            ZipMethod::Stored
        )
        .is_err()
    );
    let z_entries = vec![
        ArchiveEntry::dir("sub"),
        ArchiveEntry::file("sub/m.txt", "zip-deflate-repeat-".repeat(12).into_bytes()),
    ];
    if let Ok(zdef) = zip_encode(&z_entries, ZipMethod::Deflate) {
        assert_eq!(zip_decode(&zdef, &lim), Ok(z_entries));
        assert!(zip_decode(&zdef, &tiny).is_err());
        let mut zbd = zdef;
        let cd_pos = zbd
            .windows(4)
            .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
            .unwrap_or(0);
        zbd[cd_pos - 4] ^= 0xff;
        assert!(zip_decode(&zbd, &lim).is_err());
    }
    if let Ok(base) = zip_encode(
        &[ArchiveEntry::file("aa/m.txt", b"abcd".to_vec())],
        ZipMethod::Stored,
    ) {
        let low = ArchiveLimits {
            max_entry_count: 0,
            ..lim
        };
        assert!(zip_decode(&base, &low).is_err());
        let cd = base
            .windows(4)
            .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
            .unwrap_or(0);
        let mut slip = base.clone();
        slip[cd + 46..cd + 54].copy_from_slice(b"../m.txt");
        assert!(matches!(
            zip_decode(&slip, &lim),
            Err(ArchiveError::UnsafeArchivePath { .. })
        ));
        for (o, v) in [
            (base.len() - 6, 0xff),
            (cd, 0),
            (cd + 8, 1),
            (cd + 16, 0xff),
            (cd + 28, 0xff),
            (cd + 46, 0xff),
            (cd + 42, 0xff),
            (0, 0),
            (6, 1),
            (cd + 20, 0xff),
            (cd + 10, 99),
            (cd + 24, 99),
        ] {
            let mut t = base.clone();
            t[o] = v;
            assert!(zip_decode(&t, &lim).is_err());
        }
    }
}

fn wrap_r5_blk(flags_hi: u8, body: &[u8], lb: u8) -> Vec<u8> {
    let bc: u8 = if body.len() <= 0xff { 1 } else { 2 };
    let flags = ((lb - 1) & 7) | ((bc - 1) << 3) | flags_hi;
    let mut cs = 0x5a_u8 ^ flags;
    let mut out = vec![flags, 0];
    for k in 0..usize::from(bc) {
        let b = ((body.len() >> (k * 8)) & 0xff) as u8;
        cs ^= b;
        out.push(b);
    }
    out[1] = cs;
    out.extend_from_slice(body);
    out
}

fn build_r5_entry(
    ff: u64,
    meth: u64,
    name: &[u8],
    extra: &[u8],
    pay: &[u8],
    bad_crc: bool,
) -> Vec<u8> {
    let mut h = Vec::new();
    let hf: u64 = u64::from(!extra.is_empty()) | if pay.is_empty() { 0 } else { 2 };
    for v in [2, hf] {
        write_vint(v, &mut h);
    }
    if !extra.is_empty() {
        write_vint(extra.len() as u64, &mut h);
    }
    if !pay.is_empty() {
        write_vint(pay.len() as u64, &mut h);
    }
    for v in [ff, pay.len() as u64, 0] {
        write_vint(v, &mut h);
    }
    if (ff & 2) != 0 {
        h.extend_from_slice(&1234_u32.to_le_bytes());
    }
    if (ff & 4) != 0 {
        h.extend_from_slice(&(crc32_ieee(pay) ^ u32::from(bad_crc)).to_le_bytes());
    }
    for v in [meth << 7, 0, name.len() as u64] {
        write_vint(v, &mut h);
    }
    h.extend_from_slice(name);
    h.extend_from_slice(extra);
    let mut sz = Vec::new();
    write_vint(h.len() as u64, &mut sz);
    sz.extend_from_slice(&h);
    let mut out = RAR5_MAGIC.to_vec();
    out.extend_from_slice(&crc32_ieee(&sz).to_le_bytes());
    out.extend_from_slice(&sz);
    out.extend_from_slice(pay);
    out
}

fn build_r4_file(
    name: &[u8],
    pay: &[u8],
    method: u8,
    mflags: u16,
    fflags: u16,
    bad_crc: bool,
) -> Vec<u8> {
    let mut out = RAR4_MAGIC.to_vec();
    let mut mh = vec![0, 0, 0x73];
    mh.extend_from_slice(&mflags.to_le_bytes());
    mh.extend_from_slice(&13_u16.to_le_bytes());
    mh.resize(13, 0);
    let mc = (crc32_ieee(&mh[2..]) & 0xffff) as u16;
    mh[0..2].copy_from_slice(&mc.to_le_bytes());
    out.extend_from_slice(&mh);
    let mut fh = vec![0, 0, 0x74];
    fh.extend_from_slice(&fflags.to_le_bytes());
    fh.extend_from_slice(&((32 + name.len()) as u16).to_le_bytes());
    fh.extend_from_slice(&(pay.len() as u32).to_le_bytes());
    fh.extend_from_slice(&(pay.len() as u32).to_le_bytes());
    fh.push(3);
    fh.extend_from_slice(&(crc32_ieee(pay) ^ u32::from(bad_crc)).to_le_bytes());
    fh.extend_from_slice(&[0, 0, 0, 0, 29, method]);
    fh.extend_from_slice(&(name.len() as u16).to_le_bytes());
    fh.extend_from_slice(&[0; 4]);
    fh.extend_from_slice(name);
    let fc = (crc32_ieee(&fh[2..]) & 0xffff) as u16;
    fh[0..2].copy_from_slice(&fc.to_le_bytes());
    out.extend_from_slice(&fh);
    out.extend_from_slice(pay);
    out
}

#[test]
fn rar4_and_rar5_headers_limits_and_errors() {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 1,
        ..lim
    };
    let mut p = 0;
    assert!(read_vint(&[0x80; 11], &mut p).is_err());
    assert_eq!(rar5_extra_has_encryption(&[2, 2, 0]), Ok(false));
    assert_eq!(rar5_extra_has_encryption(&[1, 1]), Ok(true));
    assert!(rar5_extra_has_encryption(&[5, 1]).is_err());
    let r5_ok = build_r5_entry(6, 0, b"ok.txt", &[2, 2, 0], b"hi", false);
    assert!(rar_decode(&r5_ok, &lim).is_ok());
    assert!(rar_decode(&r5_ok, &tiny).is_err());
    for cut in 9..r5_ok.len() {
        assert!(rar_decode(&r5_ok[..cut], &lim).is_err());
    }
    // Malicious valid-CRC RAR5 headers truncated at every inner field boundary!
    let full_h = &r5_ok[13..r5_ok.len() - 2];
    for cut in 0..full_h.len() {
        let mut sz = Vec::new();
        write_vint(cut as u64, &mut sz);
        sz.extend_from_slice(&full_h[..cut]);
        let mut forged = RAR5_MAGIC.to_vec();
        forged.extend_from_slice(&crc32_ieee(&sz).to_le_bytes());
        forged.extend_from_slice(&sz);
        let _ = rar_decode(&forged, &lim);
    }
    assert!(rar5_extra_has_encryption(&[0x80; 11]).is_err());
    assert!(rar5_extra_has_encryption(&[1, 0x80]).is_err());
    for (ff, meth, name, ex, bad) in [
        (4_u64, 0_u64, &b"e.txt"[..], &[1_u8, 1][..], false),
        (4, 0, &[0xff], &[], false),
        (4, 0, b"../bad", &[], false),
        (4, 6, b"u.txt", &[], false),
        (4, 0, b"c.txt", &[], true),
    ] {
        assert!(rar_decode(&build_r5_entry(ff, meth, name, ex, b"hi", bad), &lim).is_err());
    }
    let ents = vec![
        ArchiveEntry::dir("d"),
        ArchiveEntry::file("d/a.txt", b"hello-hello-hello".to_vec()),
    ];
    if let Ok(mut enc) = rar5_encode(&ents, RarMethod::LzssHuffman) {
        assert_eq!(rar_decode(&enc, &lim), Ok(ents));
        let last = enc.len() - 1;
        enc[last] ^= 0xff;
        assert!(rar_decode(&enc, &lim).is_err());
        enc[8] ^= 0xff;
        assert!(rar_decode(&enc, &lim).is_err());
    }
    assert!(
        rar5_encode(
            &[ArchiveEntry::file("../x", b"a".to_vec())],
            RarMethod::Stored
        )
        .is_err()
    );
}

#[test]
fn rar4_headers_dir_and_error_paths() {
    let lim = ArchiveLimits::default();
    let r4_ok = build_r4_file(b"a.txt", b"rar4-ok", 0x30, 0, 0, false);
    assert_eq!(
        rar_decode(&r4_ok, &lim).map(|v| v[0].data.clone()),
        Ok(b"rar4-ok".to_vec())
    );
    assert!(rar_decode(&r4_ok[..25], &lim).is_err());
    assert!(rar_decode(&build_r4_file(b"dir", b"", 0x30, 0, 0x00e0, false), &lim).is_ok());
    for bad in [
        build_r4_file(b"a.txt", b"hi", 0x30, 0x0080, 0, false),
        build_r4_file(b"a.txt", b"hi", 0x30, 0, 0x0004, false),
        build_r4_file(b"a.txt", b"hi", 0x33, 0, 0, false),
        build_r4_file(b"a.txt", b"hi", 0x30, 0, 0, true),
        build_r4_file(&[0xff], b"hi", 0x30, 0, 0, false),
        b"NOTRAR!1234".to_vec(),
    ] {
        assert!(rar_decode(&bad, &lim).is_err());
    }
    for (htype, expect_ok) in [(0x74_u8, false), (0x75, true)] {
        let mut r4 = RAR4_MAGIC.to_vec();
        let mut bh = vec![0, 0, htype, 0, 0, 7, 0];
        let crc = (crc32_ieee(&bh[2..]) & 0xffff) as u16;
        bh[0..2].copy_from_slice(&crc.to_le_bytes());
        r4.extend_from_slice(&bh);
        assert_eq!(rar_decode(&r4, &lim).is_ok(), expect_ok);
    }
}

#[test]
fn rar5_lzss_bitstream_bc_ldc_cache_and_errors() {
    let lim = ArchiveLimits::default();
    let mut bw = RarBitWriter::new();
    let pairs: &[u16] = &[
        0x4003, 0x400f, 0x4001, 0x4003, 0x400f, 0x4001, 0x4000, 0x4003, 0x400f, 0x4003, 0x400f,
        0x4000, 0x4003, 0x4003, 0x4003, 0x4003, 0x3002, 0x3004, 0x7075, 0x3004, 0x7074, 0x3000,
        0x3000, 0x3002, 0x3003, 0x3007, 0x3003, 0x3000, 0x3006, 0x7017, 0x3001, 0x3004, 0x7004,
        0x3006, 0x7025, 0x3001, 0x3004, 0x7004, 0x3001, 0x3004, 0x7004, 0x3006, 0x700e, 0x3005,
        0x3000,
    ];
    for &p in pairs {
        bw.write_bits(u32::from(p & 0x0fff), u32::from(p >> 12));
    }
    for _ in 0..70 {
        bw.write_bits(65, 9);
    }
    for &(v, b) in &[
        (268_u32, 9),
        (0, 1),
        (12, 4),
        (0, 1),
        (0, 4),
        (256, 9),
        (0, 4),
        (257, 9),
        (0, 4),
    ] {
        bw.write_bits(v, b);
    }
    let (body, lb) = bw.finish();
    let full_lz = wrap_r5_blk(0xc0, &body, lb);
    assert_eq!(rar5_decompress_lzss(&full_lz, 84, &lim), Ok(vec![b'A'; 84]));
    for cut in 0..full_lz.len() {
        assert!(rar5_decompress_lzss(&full_lz[..cut], 84, &lim).is_err());
    }
    if let Ok(ht) = RarHuff::from_lengths(&[1, 0]) {
        assert!(ht.decode(&mut RarBits::new(&[0xff, 0xff])).is_err());
    }
    assert!(RarHuff::from_lengths(&[1, 1, 1]).is_err());
    assert!(RarHuff::from_lengths(&[16]).is_err());
    assert!(copy_match(&mut Vec::new(), 5, 2, 10, 10, &lim).is_err());
    assert!(rar5_decompress_lzss(&full_lz, 72, &lim).is_err());
    for bad in [
        vec![0x18, 0x5a ^ 0x18, 0, 0, 0, 0],
        vec![0x40, 0, 1, 0],
        wrap_r5_blk(0x40, &[0], 8),
        wrap_r5_blk(0xc0, &[], 1),
    ] {
        assert!(rar5_decompress_lzss(&bad, 1, &lim).is_err());
    }
}

fn write_rar5_zrun(w: &mut RarBitWriter, mut cnt: usize) {
    while cnt >= 3 {
        let take = cnt.min(10);
        w.write_bits(0b11, 2);
        w.write_bits((take - 3) as u32, 3);
        cnt -= take;
    }
    while cnt > 0 {
        w.write_bits(0b00, 2);
        cnt -= 1;
    }
}

fn build_rar5_sym257_fixture() -> (Vec<u8>, Vec<u8>) {
    let mut bw = RarBitWriter::new();
    for i in 0..20 {
        bw.write_bits(if matches!(i, 0 | 4 | 9 | 18) { 2 } else { 0 }, 4);
    }
    for _ in 0..256 {
        bw.write_bits(0b10, 2);
    }
    bw.write_bits(0b00, 2); // 256: 0
    bw.write_bits(0b10, 2); // 257: 9 (code 256)
    write_rar5_zrun(&mut bw, 4); // 258..261: 0
    bw.write_bits(0b10, 2); // 262: 9 (code 257 -> base len 2)
    bw.write_bits(0b10, 2); // 263: 9 (code 258 -> base len 3)
    write_rar5_zrun(&mut bw, 42); // 264..305: 0
    write_rar5_zrun(&mut bw, 16);
    bw.write_bits(0b01, 2); // dslot 16 -> code 0000 (dbits=7, base=256)
    bw.write_bits(0b01, 2); // dslot 17 -> code 0001
    write_rar5_zrun(&mut bw, 46);
    for _ in 0..16 {
        bw.write_bits(0b01, 2);
    }
    write_rar5_zrun(&mut bw, 44);
    bw.write_bits(256, 9); // sym 257 before prior match (last_len == 0 -> no-op)
    for b in 0..256u32 {
        bw.write_bits(b, 9);
    }
    bw.write_bits(0x42, 9);
    bw.write_bits(257, 9);
    bw.write_bits(0, 4);
    bw.write_bits(0, 3);
    bw.write_bits(0, 4);
    bw.write_bits(256, 9);
    let (body, lb) = bw.finish();
    let lz = wrap_r5_blk(0xc0, &body, lb);
    let mut expected: Vec<u8> = (0..=255u8).collect();
    expected.push(0x42);
    expected.extend_from_slice(&[0, 1, 2, 3, 4, 5]);
    (lz, expected)
}

#[test]
fn rar5_len_bonus_and_sym257_repeat_match_limits() {
    let lim = ArchiveLimits::default();
    assert_eq!(rar5_len_bonus(2, 0x100), 2);
    assert_eq!(rar5_len_bonus(2, 0x101), 3);
    assert_eq!(rar5_len_bonus(2, 0x2000), 3);
    assert_eq!(rar5_len_bonus(2, 0x2001), 4);
    assert_eq!(rar5_len_bonus(2, 0x40000), 4);
    assert_eq!(rar5_len_bonus(2, 0x40001), 5);

    let (lz, expected) = build_rar5_sym257_fixture();
    assert_eq!(
        rar5_decompress_lzss(&lz, expected.len(), &lim),
        Ok(expected.clone())
    );
    assert!(rar5_decompress_lzss(&lz, expected.len() - 1, &lim).is_err());
    let lit_lim = ArchiveLimits {
        max_uncompressed_bytes: 1,
        ..lim
    };
    assert!(rar5_decompress_lzss(&lz, expected.len(), &lit_lim).is_err());
    let match_lim = ArchiveLimits {
        max_uncompressed_bytes: 258,
        ..lim
    };
    assert!(rar5_decompress_lzss(&lz, expected.len(), &match_lim).is_err());
    for cut in 0..lz.len() {
        assert!(rar5_decompress_lzss(&lz[..cut], expected.len(), &lim).is_err());
    }
}

#[test]
fn rar5_filter_symbol_and_table_repeat_branches() {
    let lim = ArchiveLimits::default();
    // Symbol 256 (RAR5 filter) must fail closed with UnsupportedMethod(256).
    let mut fw = RarBitWriter::new();
    for i in 0..20 {
        fw.write_bits(if matches!(i, 0 | 1 | 18 | 19) { 2 } else { 0 }, 4);
    }
    for (v, b) in [
        (0b11, 2),
        (127, 7),
        (0b11, 2),
        (107, 7),
        (0b01, 2),
        (0b11, 2),
        (127, 7),
        (0b11, 2),
        (24, 7),
        (0, 1),
    ] {
        fw.write_bits(v, b);
    }
    let (fb, flb) = fw.finish();
    assert!(matches!(
        rar5_decompress_lzss(&wrap_r5_blk(0xc0, &fb, flb), 1, &lim),
        Err(ArchiveError::UnsupportedMethod { method: 256, .. })
    ));

    // Repeat-previous-length symbol 16 at position 0 must fail closed.
    let mut rw = RarBitWriter::new();
    for i in 0..20 {
        rw.write_bits(if i == 16 { 1 } else { 0 }, 4);
    }
    rw.write_bits(0, 1);
    let (rb, rlb) = rw.finish();
    assert!(matches!(
        rar5_decompress_lzss(&wrap_r5_blk(0xc0, &rb, rlb), 1, &lim),
        Err(ArchiveError::CorruptData {
            why: "RAR5 repeat without previous length",
            ..
        })
    ));

    // Symbols 16 (3-bit) and 17 (7-bit) after a prior length exercise both repeat arms.
    let mut r17 = RarBitWriter::new();
    for i in 0..20 {
        r17.write_bits(if matches!(i, 0 | 16 | 17 | 18) { 2 } else { 0 }, 4);
    }
    for (v, b) in [(0b00, 2), (0b01, 2), (0, 3), (0b10, 2), (0, 7)] {
        r17.write_bits(v, b);
    }
    let (r17b, r17lb) = r17.finish();
    assert!(rar5_decompress_lzss(&wrap_r5_blk(0xc0, &r17b, r17lb), 1, &lim).is_err());
}

#[test]
fn rar5_multiblock_table_reuse_and_early_stop() {
    let lim = ArchiveLimits::default();
    let mut mb = RarBitWriter::new();
    for i in 0..20 {
        mb.write_bits(if matches!(i, 0 | 1 | 18 | 19) { 2 } else { 0 }, 4);
    }
    for (v, b) in [
        (0b11, 2),
        (54, 7),
        (0b01, 2),
        (0b11, 2),
        (127, 7),
        (0b11, 2),
        (127, 7),
        (0b11, 2),
        (77, 7),
        (0, 1),
    ] {
        mb.write_bits(v, b);
    }
    let (mb1, mlb1) = mb.finish();
    let mut b2w = RarBitWriter::new();
    b2w.write_bits(0, 1);
    let (mb2, mlb2) = b2w.finish();
    let mut two_blk = wrap_r5_blk(0x80, &mb1, mlb1);
    two_blk.extend_from_slice(&wrap_r5_blk(0x40, &mb2, mlb2));
    assert_eq!(
        rar5_decompress_lzss(&two_blk, 2, &lim),
        Ok(vec![b'A', b'A'])
    );
    assert_eq!(rar5_decompress_lzss(&two_blk, 1, &lim), Ok(vec![b'A']));
}

#[test]
fn rar5_missing_crc_and_zip64_sentinels_fail_closed() {
    let lim = ArchiveLimits::default();
    // RAR5 file missing CRC flag (fflags = 0, unp_size = 2) fails closed.
    let mut hdr = Vec::new();
    for v in [0_u64, 2, 0, 0, 0, 1] {
        write_vint(v, &mut hdr);
    }
    hdr.push(b'a');
    let mut total_uncomp = 0_u64;
    let err = parse_rar5_file_entry(&hdr, 10, 0, 0, b"hi", &mut total_uncomp, &lim);
    assert!(matches!(
        err,
        Err(ArchiveError::CorruptData {
            why: "RAR5 file has neither CRC32 nor a supported hash",
            ..
        })
    ));
    let mut empty_hdr = Vec::new();
    for v in [0_u64, 0, 0, 0, 0, 1] {
        write_vint(v, &mut empty_hdr);
    }
    empty_hdr.push(b'e');
    assert!(parse_rar5_file_entry(&empty_hdr, 10, 0, 0, b"", &mut total_uncomp, &lim).is_ok());

    assert!(checked_zip_u32(u32::MAX as usize, "sentinel").is_err());
    assert_eq!(
        checked_zip_u32(u32::MAX as usize - 1, "ok"),
        Ok(u32::MAX - 1)
    );
    let max_entries: Vec<ArchiveEntry> = (0..usize::from(u16::MAX))
        .map(|i| ArchiveEntry::file(format!("f{i}"), Vec::new()))
        .collect();
    assert!(matches!(
        zip_encode(&max_entries, ZipMethod::Stored),
        Err(ArchiveError::CorruptData {
            why: "ZIP entry count reaches ZIP64 sentinel",
            ..
        })
    ));
    let ok_entries = &max_entries[..usize::from(u16::MAX) - 1];
    let encoded_max = zip_encode(ok_entries, ZipMethod::Stored);
    assert!(encoded_max.is_ok());
    if let Ok(bytes) = encoded_max {
        let big_lim = ArchiveLimits {
            max_entry_count: 70_000,
            ..lim
        };
        assert_eq!(zip_decode(&bytes, &big_lim).map(|v| v.len()), Ok(65_534));
    }
}
