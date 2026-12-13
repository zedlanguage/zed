//! Targeted security and format-boundary regression tests for ZIP, TAR,
//! RAR4/RAR5, and RAR5 LZSS/Huffman codecs.

#![forbid(unsafe_code)]

use super::ArchiveEntry;
use super::crc::crc32_ieee;
use super::limits::{ArchiveError, ArchiveLimits};
use super::rar::{
    RAR4_MAGIC, RAR5_MAGIC, rar_decode, rar5_extra_has_encryption, read_vint, write_vint,
};
use super::rar5_lzss::{rar5_compress_lzss, rar5_decompress_lzss};
use super::tar::{
    encode_tar_entry_header, parse_tar_number, tar_decode_auto, tar_decode_raw, tar_encode,
};
use super::zip::{ZipMethod, checked_zip_u32, zip_decode, zip_encode};

fn finalize_tar(hdr: &mut [u8; 512]) {
    hdr[148..156].fill(b' ');
    let sum: u64 = hdr.iter().map(|&b| u64::from(b)).sum();
    let oct = format!("{sum:06o}\0 ");
    hdr[148..156].copy_from_slice(oct.as_bytes());
}

fn push_tar_blk(out: &mut Vec<u8>, name: &[u8], size: usize, tf: u8, body: &[u8]) {
    let mut hdr = [0_u8; 512];
    hdr[..name.len()].copy_from_slice(name);
    hdr[124..136].copy_from_slice(format!("{size:011o}\0").as_bytes());
    hdr[156] = tf;
    hdr[257..263].copy_from_slice(b"ustar\0");
    finalize_tar(&mut hdr);
    out.extend_from_slice(&hdr);
    out.extend_from_slice(body);
    let pad = (512 - (body.len() % 512)) % 512;
    out.resize(out.len() + pad, 0);
}

#[test]
fn zip_lfh_panic_strong_enc_zip64_cd_size_and_encode_regressions() {
    let lim = ArchiveLimits::default();
    // 1. Forged LFH `lname_len = 65535` with `comp_size = 0` returns Err(Truncated) safely.
    if let Ok(mut empty_z) = zip_encode(&[ArchiveEntry::file("e.txt", vec![])], ZipMethod::Stored) {
        empty_z[26..28].copy_from_slice(&u16::MAX.to_le_bytes());
        assert!(matches!(
            zip_decode(&empty_z, &lim),
            Err(ArchiveError::Truncated { .. })
        ));
    }
    // 2. Strong encryption flag `0x0040` in CD and LFH -> EncryptedArchive.
    if let Ok(base) = zip_encode(
        &[ArchiveEntry::file("s.txt", b"secret".to_vec())],
        ZipMethod::Stored,
    ) {
        let cd = base
            .windows(4)
            .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
            .unwrap_or(0);
        let (mut enc_cd, mut enc_lfh) = (base.clone(), base.clone());
        enc_cd[cd + 8] |= 0x40;
        enc_lfh[6] |= 0x40;
        assert!(matches!(
            zip_decode(&enc_cd, &lim),
            Err(ArchiveError::EncryptedArchive { .. })
        ));
        assert!(matches!(
            zip_decode(&enc_lfh, &lim),
            Err(ArchiveError::EncryptedArchive { .. })
        ));
        // 3. Unresolved ZIP64 sentinels in CD (no extra) and EOCD (no ZIP64 locator).
        let (mut bad_z64, mut bad_eocd) = (base.clone(), base.clone());
        bad_z64[cd + 24..cd + 28].copy_from_slice(&u32::MAX.to_le_bytes());
        let elen = bad_eocd.len();
        bad_eocd[elen - 12..elen - 10].copy_from_slice(&u16::MAX.to_le_bytes());
        assert!(matches!(
            zip_decode(&bad_z64, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
        assert!(matches!(
            zip_decode(&bad_eocd, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
        // 4. Forged `cd_size` exceeding `eocd_pos - cd_off` -> CorruptData.
        let mut bad_cdsz = base;
        bad_cdsz[elen - 10..elen - 6].copy_from_slice(&999_u32.to_le_bytes());
        assert!(matches!(
            zip_decode(&bad_cdsz, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
    }
    // 5. Forged `cd_entries = 1` on a 2-entry CD -> CorruptData.
    if let Ok(mut two) = zip_encode(
        &[
            ArchiveEntry::file("a.txt", b"1".to_vec()),
            ArchiveEntry::file("b.txt", b"2".to_vec()),
        ],
        ZipMethod::Stored,
    ) {
        let len = two.len();
        two[len - 12..len - 10].copy_from_slice(&1_u16.to_le_bytes());
        assert!(matches!(
            zip_decode(&two, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
    }
}

#[test]
fn zip_over_inflation_stored_mismatch_and_encode_limits() {
    let lim = ArchiveLimits::default();
    let payload = "zip-over-inflate-check-".repeat(20).into_bytes();
    if let Ok(zdef) = zip_encode(&[ArchiveEntry::file("d.txt", payload)], ZipMethod::Deflate) {
        let cd = zdef
            .windows(4)
            .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
            .unwrap_or(0);
        // Forged `uncomp_size = 2` on larger DEFLATE payload fails immediately in inflate_raw.
        let (mut small_u, mut big_u) = (zdef.clone(), zdef);
        small_u[cd + 24..cd + 28].copy_from_slice(&2_u32.to_le_bytes());
        assert!(matches!(
            zip_decode(&small_u, &lim),
            Err(ArchiveError::OutputLimitExceeded { .. })
        ));
        // Forged larger `uncomp_size` on shorter DEFLATE payload -> CorruptData.
        big_u[cd + 24..cd + 28].copy_from_slice(&9_999_u32.to_le_bytes());
        assert!(matches!(
            zip_decode(&big_u, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
    }
    // `zip_encode` fails closed on `> u16::MAX` entries, `> u16::MAX` path, and `> u32::MAX` offset/size.
    let too_many = vec![ArchiveEntry::dir("d"); usize::from(u16::MAX) + 1];
    assert!(matches!(
        zip_encode(&too_many, ZipMethod::Stored),
        Err(ArchiveError::CorruptData { .. })
    ));
    let long_name = "a".repeat(usize::from(u16::MAX) + 1);
    assert!(matches!(
        zip_encode(&[ArchiveEntry::dir(long_name)], ZipMethod::Stored),
        Err(ArchiveError::CorruptData { .. })
    ));
    assert!(matches!(
        checked_zip_u32(u32::MAX as usize + 1, "test"),
        Err(ArchiveError::CorruptData { .. })
    ));
    // Truncated ZIP64 extra field (`tag 0x0001` with only 8 bytes for 3 `0xFFFF_FFFF` sentinels).
    let body = b"abc";
    let crc = crc32_ieee(body);
    let mut z = vec![0x50, 0x4b, 3, 4, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for w in [crc, 3_u32, 3] {
        z.extend_from_slice(&w.to_le_bytes());
    }
    z.extend_from_slice(&[1, 0, 0, 0, b'a', b'a', b'b', b'c']);
    let cd_off = z.len() as u32;
    let ex = [1_u8, 0, 8, 0, 3, 0, 0, 0, 0, 0, 0, 0]; // only 8 bytes, missing comp & local_off!
    z.extend_from_slice(&[0x50, 0x4b, 1, 2, 45, 3, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    z.extend_from_slice(&crc.to_le_bytes());
    z.extend_from_slice(&[0xff; 8]);
    z.extend_from_slice(&[1, 0, ex.len() as u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    z.extend_from_slice(&[0xff; 4]);
    z.push(b'a');
    z.extend_from_slice(&ex);
    let cd_sz = z.len() as u32 - cd_off;
    z.extend_from_slice(&[0x50, 0x4b, 5, 6, 0, 0, 0, 0, 1, 0, 1, 0]);
    z.extend_from_slice(&cd_sz.to_le_bytes());
    z.extend_from_slice(&cd_off.to_le_bytes());
    z.extend_from_slice(&[0, 0]);
    assert!(matches!(
        zip_decode(&z, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
}

#[test]
fn tar_pax_gnu_ordering_base256_truncation_and_large_header_regressions() {
    let lim = ArchiveLimits::default();
    // 1. PAX `'x'` `size=4` followed by GNU `'L'` + regular file `'0'` decodes cleanly!
    let mut stream = Vec::new();
    let pax_sz = b"9 size=4\n";
    push_tar_blk(&mut stream, b"PaxHeaders/sz", pax_sz.len(), b'x', pax_sz);
    let gnu_name = b"pax/gnu/long.txt\0";
    push_tar_blk(
        &mut stream,
        b"././@LongLink",
        gnu_name.len(),
        b'L',
        gnu_name,
    );
    push_tar_blk(&mut stream, b"short", 0, b'0', b"xyzw");
    stream.resize(stream.len() + 1024, 0);
    assert_eq!(
        tar_decode_raw(&stream, &lim),
        Ok(vec![ArchiveEntry::file("pax/gnu/long.txt", b"xyzw")])
    );
    // 2. Malformed PAX record inside TAR stream fails closed with CorruptData.
    let mut bad_pax = Vec::new();
    push_tar_blk(&mut bad_pax, b"PaxHeaders/bad", 6, b'x', b"badrec");
    bad_pax.resize(bad_pax.len() + 1024, 0);
    assert!(matches!(
        tar_decode_raw(&bad_pax, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 3. Base-256 negative (`0xff`) and `> 64`-bit (`field[1..4] != 0`) fail closed.
    assert!(matches!(
        parse_tar_number(&[0xff; 12], 0),
        Err(ArchiveError::CorruptData { .. })
    ));
    assert!(matches!(
        parse_tar_number(&[0x80, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], 0),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 4. Truncated `< 512`-byte non-zero TAR returns Truncated (both standalone and trailing).
    assert!(matches!(
        tar_decode_raw(&[b'A'; 100], &lim),
        Err(ArchiveError::Truncated { .. })
    ));
    if let Ok(mut ok_tar) = tar_encode(&[ArchiveEntry::file("a.txt", b"hi".to_vec())]) {
        ok_tar.truncate(1024);
        ok_tar.extend_from_slice(&[b'Z'; 100]);
        assert!(matches!(
            tar_decode_raw(&ok_tar, &lim),
            Err(ArchiveError::Truncated { .. })
        ));
    }
    // 5. `encode_tar_entry_header` emits PAX `size=` record when `size >= (1 << 33)`.
    let mut big_hdr = Vec::new();
    encode_tar_entry_header("big.bin", b'0', 1_u64 << 33, &mut big_hdr);
    assert_eq!(big_hdr[156], b'x');
    assert!(
        std::str::from_utf8(&big_hdr[512..540])
            .unwrap_or("")
            .contains("size=8589934592\n")
    );
}

#[test]
fn tar_dir_pax_global_symlink_and_error_coverage() {
    let lim = ArchiveLimits::default();
    let long_p = format!("{}f.txt", "deep/".repeat(24));
    let ents = vec![ArchiveEntry::dir("sub"), ArchiveEntry::file(long_p, b"ok")];
    if let Ok(t) = tar_encode(&ents) {
        assert_eq!(tar_decode_auto(&t, &lim), Ok(ents));
        let mut bad_cs = t.clone();
        bad_cs[148] ^= 1;
        assert!(matches!(
            tar_decode_raw(&bad_cs, &lim),
            Err(ArchiveError::CorruptChecksum { .. })
        ));
        let low_ent = ArchiveLimits {
            max_entry_count: 0,
            ..lim
        };
        assert!(tar_decode_raw(&t, &low_ent).is_err());
    }
    let mut misc = Vec::new();
    push_tar_blk(&mut misc, b"./", 0, b'5', &[]);
    push_tar_blk(&mut misc, b"PaxHeaders/g", 9, b'g', b"9 size=9\n");
    push_tar_blk(&mut misc, b"lnk", 0, b'2', &[]);
    push_tar_blk(&mut misc, b"g.txt", 2, b'0', b"hi");
    misc.resize(misc.len() + 1024, 0);
    assert_eq!(
        tar_decode_raw(&misc, &lim),
        Ok(vec![ArchiveEntry::file("g.txt", b"hi")])
    );
    assert!(matches!(
        tar_decode_raw(&misc[..2560], &lim),
        Err(ArchiveError::Truncated { .. })
    ));
    assert!(tar_encode(&[ArchiveEntry::file("../x", vec![])]).is_err());
}

fn make_forged_r5(
    extra_decl: u64,
    unp_decl: u64,
    meth: u64,
    name_len_decl: u64,
    name: &[u8],
    extra: &[u8],
    pay: &[u8],
) -> Vec<u8> {
    let mut h = Vec::new();
    let hf: u64 = u64::from(extra_decl > 0) | if pay.is_empty() { 0 } else { 2 };
    for v in [2, hf] {
        write_vint(v, &mut h);
    }
    if extra_decl > 0 {
        write_vint(extra_decl, &mut h);
    }
    if !pay.is_empty() {
        write_vint(pay.len() as u64, &mut h);
    }
    for v in [4_u64, unp_decl, 0] {
        write_vint(v, &mut h);
    }
    h.extend_from_slice(&crc32_ieee(pay).to_le_bytes());
    for v in [meth << 7, 0, name_len_decl] {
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

fn push_r4_block(out: &mut Vec<u8>, htype: u8, flags: u16, body: &[u8], tail: &[u8]) {
    let mut hdr = vec![0, 0, htype];
    hdr.extend_from_slice(&flags.to_le_bytes());
    hdr.extend_from_slice(&((7 + body.len()) as u16).to_le_bytes());
    hdr.extend_from_slice(body);
    let crc = (crc32_ieee(&hdr[2..]) & 0xffff) as u16;
    hdr[0..2].copy_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(tail);
}

#[test]
fn rar5_and_rar4_header_boundary_long_block_and_unp_size_regressions() {
    let lim = ArchiveLimits::default();
    // 1. RAR5 forged `extra_size` overflowing `hdr_end` (both > remaining hdr and overlapping name).
    let r5_ex1 = make_forged_r5(500, 2, 0, 5, b"a.txt", &[1, 1], b"hi");
    let r5_ex2 = make_forged_r5(4, 2, 0, 5, b"a.txt", &[1, 1], b"hi");
    let r5_nm = make_forged_r5(0, 2, 0, 99, b"a.txt", &[], b"hi");
    // 2. RAR5 Stored and LZSS `unp_size` mismatch fail closed with CorruptData.
    let r5_st = make_forged_r5(0, 9, 0, 5, b"a.txt", &[], b"hi");
    let lz = rar5_compress_lzss(b"hello-world");
    let r5_lz = make_forged_r5(0, 99, 1, 5, b"a.txt", &[], &lz);
    for bad in [&r5_ex1, &r5_ex2, &r5_nm, &r5_st, &r5_lz] {
        assert!(matches!(
            rar_decode(bad, &lim),
            Err(ArchiveError::CorruptData { .. })
        ));
    }
    // 3. Oversubscribed RAR5 Huffman tree in bitstream fails closed with CorruptData.
    let ov_body = [0x11_u8; 10];
    let ov_flags = 0xc7_u8;
    let ov_csum = 0x5a_u8 ^ ov_flags ^ (ov_body.len() as u8);
    let mut ov = vec![ov_flags, ov_csum, ov_body.len() as u8];
    ov.extend_from_slice(&ov_body);
    assert!(matches!(
        rar5_decompress_lzss(&ov, 4, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 4. RAR5 encrypted header block (`htype == 4`) -> EncryptedArchive.
    let mut r5_enc = RAR5_MAGIC.to_vec();
    let enc_hdr = [2_u8, 4, 0];
    r5_enc.extend_from_slice(&crc32_ieee(&enc_hdr).to_le_bytes());
    r5_enc.extend_from_slice(&enc_hdr);
    assert!(matches!(
        rar_decode(&r5_enc, &lim),
        Err(ArchiveError::EncryptedArchive { .. })
    ));
}

#[test]
fn rar4_header_boundary_long_block_and_unp_size_regressions() {
    let lim = ArchiveLimits::default();
    // RAR4 `LONG_BLOCK` (`0x8000`) service block `0x7a` skips cleanly to next `0x74` file.
    let mut r4 = RAR4_MAGIC.to_vec();
    push_r4_block(&mut r4, 0x73, 0, &[0; 6], &[]);
    push_r4_block(&mut r4, 0x7a, 0x8000, &4_u32.to_le_bytes(), b"CMT!");
    let mut fbody = Vec::new();
    fbody.extend_from_slice(&2_u32.to_le_bytes()); // pack_size
    fbody.extend_from_slice(&2_u32.to_le_bytes()); // unp_size
    fbody.push(3);
    fbody.extend_from_slice(&crc32_ieee(b"ok").to_le_bytes());
    fbody.extend_from_slice(&[0, 0, 0, 0, 29, 0x30]);
    fbody.extend_from_slice(&5_u16.to_le_bytes());
    fbody.extend_from_slice(&[0; 4]);
    fbody.extend_from_slice(b"f.txt");
    push_r4_block(&mut r4, 0x74, 0, &fbody, b"ok");
    assert_eq!(
        rar_decode(&r4, &lim),
        Ok(vec![ArchiveEntry::file("f.txt", b"ok")])
    );
    // RAR4 `LONG_BLOCK` < 11 bytes, truncated `ADD_SIZE`, filename > hsize, and `unp_size` mismatch.
    let mut r4_short_lb = RAR4_MAGIC.to_vec();
    push_r4_block(&mut r4_short_lb, 0x7a, 0x8000, &[], &[]);
    assert!(matches!(
        rar_decode(&r4_short_lb, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    let mut r4_trunc_lb = RAR4_MAGIC.to_vec();
    push_r4_block(&mut r4_trunc_lb, 0x7a, 0x8000, &99_u32.to_le_bytes(), b"x");
    assert!(matches!(
        rar_decode(&r4_trunc_lb, &lim),
        Err(ArchiveError::Truncated { .. })
    ));
    let mut r4_bad_nm = RAR4_MAGIC.to_vec();
    let mut bad_fb = fbody.clone();
    bad_fb[19..21].copy_from_slice(&99_u16.to_le_bytes());
    push_r4_block(&mut r4_bad_nm, 0x74, 0, &bad_fb, b"ok");
    assert!(matches!(
        rar_decode(&r4_bad_nm, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    let mut r4_bad_unp = RAR4_MAGIC.to_vec();
    let mut bad_unp = fbody;
    bad_unp[4..8].copy_from_slice(&99_u32.to_le_bytes());
    push_r4_block(&mut r4_bad_unp, 0x74, 0, &bad_unp, b"ok");
    assert!(matches!(
        rar_decode(&r4_bad_unp, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    let low_ent = ArchiveLimits {
        max_entry_count: 0,
        ..lim
    };
    assert!(rar_decode(&r4, &low_ent).is_err());
}

#[test]
fn rar5_vint_10th_byte_overflow_and_extra_record_boundary_regressions() {
    let mut buf = Vec::new();
    write_vint(u64::MAX, &mut buf);
    assert_eq!(buf.len(), 10);
    let mut pos = 0;
    assert_eq!(read_vint(&buf, &mut pos), Ok(u64::MAX));
    assert_eq!(pos, 10);

    // 10th byte with bit 1 set (0x02) overflows u64 and must be rejected.
    let overflow = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    let mut pos2 = 0;
    assert!(matches!(
        read_vint(&overflow, &mut pos2),
        Err(ArchiveError::CorruptData {
            why: "RAR5 vint overflowed u64",
            ..
        })
    ));

    // 10th byte with continuation bit only (0x80) exceeds 10 bytes and must be rejected.
    let too_long = [0x80; 11];
    let mut pos3 = 0;
    assert!(matches!(
        read_vint(&too_long, &mut pos3),
        Err(ArchiveError::CorruptData {
            why: "RAR5 vint exceeded 10 bytes",
            ..
        })
    ));

    // Record 1 has size 0, followed by bytes `[0x01, 0x01]` that look like an
    // encryption record if read past the empty record boundary.
    let empty_rec = [0x00, 0x01, 0x01];
    assert!(matches!(
        rar5_extra_has_encryption(&empty_rec),
        Err(ArchiveError::Truncated { .. })
    ));

    // Record 1 has size 1 with continuation byte 0x81 truncated at the record boundary,
    // followed by a second record.
    let truncated_vint = [0x01, 0x81, 0x01, 0x01];
    assert!(matches!(
        rar5_extra_has_encryption(&truncated_vint),
        Err(ArchiveError::Truncated { .. })
    ));

    // Valid non-encrypted extra record followed by valid encrypted record (type = 1).
    let valid = [0x01, 0x02, 0x01, 0x01];
    assert_eq!(rar5_extra_has_encryption(&valid), Ok(true));
}
