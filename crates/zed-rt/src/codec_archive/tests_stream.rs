//! Whitebox unit tests for `crc`, `deflate`, `bzip2`, `lzma`, and `xz`
//! internals, framing, truncation resilience, and error branches.

#![forbid(unsafe_code)]

use std::hint::black_box;

use super::bzip2::{
    BzHuff, MsbReader, bzip2_decode, decode_mtf_bwt, inverse_bwt_and_rle1, read_huffman_tables,
    read_selectors, read_symbol_map,
};
use super::bzip2_enc::bzip2_encode;
use super::crc::{
    CRC32_BZIP2_TABLE, CRC32_IEEE_T8, CRC32_IEEE_TABLE, CRC64_XZ_TABLE, crc32_bzip2, crc32_ieee,
    crc64_xz, make_crc32_bzip2_table, make_crc32_ieee_slicing8, make_crc32_ieee_table,
    make_crc64_xz_table, sha256,
};
use super::deflate::{BitReader, HuffTable, inflate_raw};
use super::deflate_enc::{
    FIXED_LIT_LUT, LEN_CODE_LUT, deflate_raw, make_fixed_lit_lut, make_len_code_lut,
};
use super::limits::{ArchiveError, ArchiveLimits};
use super::lzma::lzma2_decode_with_consumed;
use super::lzma_enc::lzma2_encode;
use super::rar::write_vint;
use super::xz::{decode_vli, xz_decode, xz_encode};

#[test]
fn crc_and_deflate_internal_and_truncation_paths() {
    assert_eq!(black_box(make_crc32_ieee_table())[1], CRC32_IEEE_TABLE[1]);
    assert_eq!(black_box(make_crc32_bzip2_table())[1], CRC32_BZIP2_TABLE[1]);
    assert_eq!(black_box(make_crc64_xz_table())[1], CRC64_XZ_TABLE[1]);
    assert_eq!(
        black_box(make_crc32_ieee_slicing8())[0][1],
        CRC32_IEEE_T8[0][1]
    );
    assert_eq!(black_box(make_fixed_lit_lut())[0], FIXED_LIT_LUT[0]);
    assert_eq!(black_box(make_len_code_lut())[3], LEN_CODE_LUT[3]);
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        ..lim
    };
    let stored = [0x01, 4, 0, !4_u8, 0xff, b'Z', b'e', b'd', b'!'];
    assert_eq!(inflate_raw(&stored, &lim), Ok(b"Zed!".to_vec()));
    assert!(inflate_raw(&stored, &tiny).is_err());
    for bad in [
        &[0x01, 4, 0, 0, 0][..],
        &[0x01, 4, 0, !4_u8, 0xff, b'Z'],
        &[],
        &[0xf5, 0, 0, 0],
        &[0x1b, 0x03, 0],
        &[0x03, 0x3e, 0],
        &[0x03, 0x02, 0],
        &[0x01, 1],
        &[0x05, 0],
        &[0x03],
        &[0x07],
    ] {
        assert!(inflate_raw(bad, &lim).is_err());
    }
    assert!(HuffTable::from_lengths(&[1, 1, 1]).is_err());
    if let Ok(ht) = HuffTable::from_lengths(&[1, 0, 0]) {
        assert!(ht.decode(&mut BitReader::new(&[0xff, 0xff])).is_err());
    }
    let hdr_bits: u64 = 0b101 | (0b010_010_010_010_u64 << 17);
    let mut dyn_over = vec![0_u8; 40];
    dyn_over[..8].copy_from_slice(&(hdr_bits | (0xeeee_ee00_u64 << 29)).to_le_bytes());
    dyn_over[7..32].fill(0xee);
    assert!(inflate_raw(&dyn_over, &lim).is_err());
    let mut dyn_z = vec![0_u8; 16];
    let z_pat: u64 = 0b11 | (0x7f << 2) | (0b11 << 9) | (0x7f << 11);
    dyn_z[..8].copy_from_slice(&(hdr_bits | (z_pat << 29)).to_le_bytes());
    assert!(inflate_raw(&dyn_z, &lim).is_err());
    let sample = "alpha-beta-gamma-0123456789-delta\n"
        .repeat(12)
        .into_bytes();
    let enc = deflate_raw(&sample);
    assert_eq!(inflate_raw(&enc, &lim), Ok(sample));
    assert!(inflate_raw(&enc, &tiny).is_err());
    for cut in 0..enc.len() {
        assert!(inflate_raw(&enc[..cut], &lim).is_err());
    }
    let mut big = Vec::new();
    for i in 0_u32..40 {
        big.extend_from_slice(format!("row-{i:03}-alpha-beta-gamma-0123456789\n").as_bytes());
    }
    if let Ok(mut child) = std::process::Command::new("/usr/bin/gzip")
        .args(["-9", "-c"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
    {
        if let Some(mut stdin) = child.stdin.take() {
            let _ = std::io::Write::write_all(&mut stdin, &big);
        }
        if let Ok(out) = child.wait_with_output()
            && out.stdout.len() > 18
        {
            let dyn_raw = &out.stdout[10..out.stdout.len() - 8];
            assert_eq!(inflate_raw(dyn_raw, &lim), Ok(big));
            for cut in 0..dyn_raw.len() {
                assert!(inflate_raw(&dyn_raw[..cut], &lim).is_err());
            }
        }
    }
}

#[test]
fn bzip2_internal_truncation_and_randomized_paths() {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        ..lim
    };
    assert!(MsbReader::new(&[]).read_bits(8).is_err());
    assert!(
        BzHuff::from_lengths(&[1, 2])
            .decode(&mut MsbReader::new(&[0xff]))
            .is_err()
    );
    assert!(read_symbol_map(&mut MsbReader::new(&[0, 0])).is_err());
    assert!(read_selectors(&mut MsbReader::new(&[0, 0]), 2).is_err());
    assert!(read_selectors(&mut MsbReader::new(&[0, 3, 0xff]), 2).is_err());
    assert!(read_huffman_tables(&mut MsbReader::new(&[0, 0]), 1, 2).is_err());
    let tbls = [BzHuff::from_lengths(&[2, 2, 2, 2])];
    for bs in [&[0x0c_u8][..], &[0xaa]] {
        assert!(decode_mtf_bwt(&mut MsbReader::new(bs), b"ab", &[0], &tbls, 1).is_err());
    }
    let mut out = Vec::new();
    assert!(inverse_bwt_and_rle1(&[], 0, false, 1, &mut out, &lim).is_ok());
    assert!(inverse_bwt_and_rle1(b"ab", 5, false, 2, &mut out, &lim).is_err());
    assert!(inverse_bwt_and_rle1(b"xxxx", 0, false, 4, &mut out, &lim).is_err());
    verify_bzip2_randomized_kat(&lim);
    assert!(bzip2_decode(&[], &lim).is_err());
    assert!(bzip2_decode(b"BZh9short", &lim).is_err());
    assert!(bzip2_decode(b"BZh000000000000", &lim).is_err());
    let sample = "zed-bzip2-row-0123456789-aaaaabbbbb\n"
        .repeat(16)
        .into_bytes();
    let enc = bzip2_encode(&sample);
    assert_eq!(bzip2_decode(&enc, &lim), Ok(sample));
    assert!(bzip2_decode(&enc, &tiny).is_err());
    for cut in 0..enc.len() {
        assert!(bzip2_decode(&enc[..cut], &lim).is_err());
    }
    let mut bad_blk = enc.clone();
    bad_blk[4] ^= 0xff;
    assert!(bzip2_decode(&bad_blk, &lim).is_err());
    let mut bad_crc = enc.clone();
    bad_crc[12] ^= 0xff;
    assert!(bzip2_decode(&bad_crc, &lim).is_err());
    let mut bad_comb = bzip2_encode(b"");
    let clen = bad_comb.len();
    bad_comb[clen - 2] ^= 0xff;
    assert!(bzip2_decode(&bad_comb, &lim).is_err());
    let bad_grp = [
        b'B', b'Z', b'h', b'9', 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0, 0, 0, 0, 0, 0, 0, 0, 0x80,
        0, 0x80, 0, 0x20, 0,
    ];
    assert!(bzip2_decode(&bad_grp, &lim).is_err());
}

fn verify_bzip2_randomized_kat(lim: &ArchiveLimits) {
    let orig_rand: Vec<u8> = (0..1400_usize).map(|i| ((i * 7 + 3) % 251) as u8).collect();
    let mut pre_flipped = orig_rand.clone();
    pre_flipped[617] ^= 1;
    pre_flipped[1337] ^= 1;
    let mut enc_rand = bzip2_encode(&pre_flipped);
    let expected_crc = crc32_bzip2(&orig_rand);
    enc_rand[10..14].copy_from_slice(&expected_crc.to_be_bytes());
    enc_rand[14] |= 0x80;
    let total_bits = enc_rand.len() * 8;
    let mut patched = false;
    for bit_off in 120..total_bits.saturating_sub(80) {
        let mut window = 0_u64;
        for b in 0..48 {
            let p = bit_off + b;
            let bit = (enc_rand[p >> 3] >> (7 - (p & 7))) & 1;
            window = (window << 1) | u64::from(bit);
        }
        if window == 0x1772_4538_5090 {
            for b in 0..32 {
                let p = bit_off + 48 + b;
                let want = ((expected_crc >> (31 - b)) & 1) as u8;
                let mask = 1_u8 << (7 - (p & 7));
                if want == 1 {
                    enc_rand[p >> 3] |= mask;
                } else {
                    enc_rand[p >> 3] &= !mask;
                }
            }
            patched = true;
            break;
        }
    }
    assert!(patched, "failed to locate bzip2 stream-end magic");
    assert_eq!(bzip2_decode(&enc_rand, lim), Ok(orig_rand));
}

fn make_xz(
    chk: u8,
    nf: u8,
    fid: u64,
    decl: (Option<u64>, Option<u64>),
    l2: &[u8],
    raw: &[u8],
) -> Vec<u8> {
    let mut out = vec![0xfd, 0x37, 0x7a, 0x58, 0x5a, 0x00, 0x00, chk];
    out.extend_from_slice(&crc32_ieee(&out[6..8]).to_le_bytes());
    let mut bh = vec![0_u8, (nf - 1) & 3];
    if let Some(c) = decl.0 {
        bh[1] |= 0x40;
        write_vint(c, &mut bh);
    }
    if let Some(u) = decl.1 {
        bh[1] |= 0x80;
        write_vint(u, &mut bh);
    }
    write_vint(fid, &mut bh);
    bh.extend_from_slice(&[1, 0x16]);
    bh.resize((bh.len() + 7) & !3, 0);
    let bh_len = bh.len();
    bh[0] = (bh_len / 4 - 1) as u8;
    let bhc = crc32_ieee(&bh[..bh_len - 4]).to_le_bytes();
    bh[bh_len - 4..].copy_from_slice(&bhc);
    out.extend_from_slice(&bh);
    out.extend_from_slice(l2);
    out.resize(12 + bh_len + ((l2.len() + 3) & !3), 0);
    let clen = match chk {
        0x01 => {
            out.extend_from_slice(&crc32_ieee(raw).to_le_bytes());
            4
        }
        0x04 => {
            out.extend_from_slice(&crc64_xz(raw).to_le_bytes());
            8
        }
        0x0a => {
            out.extend_from_slice(&sha256(raw));
            32
        }
        _ => 0,
    };
    let idx = out.len();
    out.push(0x00);
    for v in [1_u64, (bh_len + l2.len() + clen) as u64, raw.len() as u64] {
        write_vint(v, &mut out);
    }
    out.resize(idx + ((out.len() - idx + 3) & !3), 0);
    out.extend_from_slice(&crc32_ieee(&out[idx..]).to_le_bytes());
    let b = ((((out.len() - idx) / 4) - 1) as u32).to_le_bytes();
    let fb = [b[0], b[1], b[2], b[3], 0, chk];
    out.extend_from_slice(&crc32_ieee(&fb).to_le_bytes());
    out.extend_from_slice(&fb);
    out.extend_from_slice(b"YZ");
    out
}

#[test]
fn xz_internal_framing_checks_and_truncation_paths() {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        ..lim
    };
    let mut pos = 0;
    assert!(decode_vli(&[0x80; 10], &mut pos).is_err());
    let ucont = [0x01, 0, 1, b'A', b'B', 0x02, 0, 1, b'C', b'D', 0x00];
    let ok = make_xz(0x01, 1, 0x21, (Some(11), Some(4)), &ucont, b"ABCD");
    assert_eq!(xz_decode(&ok, &lim), Ok(b"ABCD".to_vec()));
    assert!(xz_decode(&ok, &tiny).is_err());
    for cut in 0..ok.len() {
        assert!(xz_decode(&ok[..cut], &lim).is_err());
    }
    for chk in [0x00_u8, 0x01, 0x04, 0x0a] {
        let mut s = make_xz(chk, 1, 0x21, (None, None), &ucont, b"ABCD");
        assert_eq!(xz_decode(&s, &lim), Ok(b"ABCD".to_vec()));
        if chk != 0x00 {
            let p = s.len() - 21;
            s[p] ^= 0xff;
            assert!(matches!(
                xz_decode(&s, &lim),
                Err(ArchiveError::CorruptChecksum { .. })
            ));
        }
    }
    for bad_xz in [
        make_xz(0x02, 1, 0x21, (None, None), &[0], b""),
        make_xz(0x00, 2, 0x21, (None, None), &[0], b""),
        make_xz(0x00, 1, 0x04, (None, None), &[0], b""),
        make_xz(0x00, 1, 0x21, (Some(99), None), &[0], b""),
        make_xz(0x00, 1, 0x21, (None, Some(99)), &[0], b""),
    ] {
        assert!(xz_decode(&bad_xz, &lim).is_err());
    }
    let fl = ok.len();
    for (i, v) in [
        (0, 0xff_u8),
        (8, 0xff),
        (13, 1),
        (fl - 1, 0xff),
        (fl - 12, 0xff),
        (fl - 13, 0xff),
        (fl - 19, 3),
        (fl - 18, 1),
    ] {
        let mut t = ok.clone();
        t[i] ^= v;
        assert!(xz_decode(&t, &lim).is_err());
    }
    let (mut b2, mut b4) = (ok.clone(), ok);
    b2[6] = 1;
    let hc = crc32_ieee(&b2[6..8]).to_le_bytes();
    b2[8..12].copy_from_slice(&hc);
    assert!(xz_decode(&b2, &lim).is_err());
    b4[fl - 3] ^= 1;
    let fc = crc32_ieee(&b4[fl - 8..fl - 2]).to_le_bytes();
    b4[fl - 12..fl - 8].copy_from_slice(&fc);
    assert!(xz_decode(&b4, &lim).is_err());
    let mut padded = xz_encode(b"pad-check-payload-0123456789-pad-check");
    padded.extend_from_slice(&[0, 0, 0, 0]);
    assert_eq!(
        xz_decode(&padded, &lim),
        Ok(b"pad-check-payload-0123456789-pad-check".to_vec())
    );
}

#[test]
fn xz_and_lzma2_reserved_flags_padding_and_trailing_byte_regressions() {
    let lim = ArchiveLimits::default();
    // 121-byte raw -> 125-byte LZMA2 stream (3 B block pad) & unpad=141 (2 B VLI -> 3 B index pad).
    let raw = vec![b'A'; 121];
    let mut ucont = vec![0x01_u8, 0, 120];
    ucont.extend_from_slice(&raw);
    ucont.push(0x00);
    let base = make_xz(0x01, 1, 0x21, (None, None), &ucont, &raw);
    assert_eq!(xz_decode(&base, &lim), Ok(raw));
    let bh_len = (usize::from(base[12]) + 1) * 4;
    // 1. Non-zero reserved block flags `(flags & 0x3c) != 0` (with valid block header CRC).
    let mut bad_flags = base.clone();
    bad_flags[13] |= 0x04;
    let hc = crc32_ieee(&bad_flags[12..12 + bh_len - 4]).to_le_bytes();
    bad_flags[12 + bh_len - 4..12 + bh_len].copy_from_slice(&hc);
    assert!(matches!(
        xz_decode(&bad_flags, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 2. LZMA2 dict-size property byte `41` (`> 40`, with valid block header CRC).
    let mut bad_prop = base.clone();
    bad_prop[16] = 41;
    let hc = crc32_ieee(&bad_prop[12..12 + bh_len - 4]).to_le_bytes();
    bad_prop[12 + bh_len - 4..12 + bh_len].copy_from_slice(&hc);
    assert!(matches!(
        xz_decode(&bad_prop, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 3. Non-zero block header padding byte (with valid block header CRC).
    let mut bad_hpad = base.clone();
    bad_hpad[17] = 1;
    let hc = crc32_ieee(&bad_hpad[12..12 + bh_len - 4]).to_le_bytes();
    bad_hpad[12 + bh_len - 4..12 + bh_len].copy_from_slice(&hc);
    assert!(matches!(
        xz_decode(&bad_hpad, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 4. Non-zero block padding byte.
    let mut bad_bpad = base.clone();
    bad_bpad[12 + bh_len + ucont.len()] = 0x55;
    assert!(matches!(
        xz_decode(&bad_bpad, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 5. Non-zero index padding byte (with valid index CRC).
    let idx_start = 12 + bh_len + ((ucont.len() + 3) & !3) + 4;
    let idx_crc_pos = base.len() - 16;
    let mut bad_ipad = base;
    bad_ipad[idx_crc_pos - 1] = 0x01;
    let ic = crc32_ieee(&bad_ipad[idx_start..idx_crc_pos]).to_le_bytes();
    bad_ipad[idx_crc_pos..idx_crc_pos + 4].copy_from_slice(&ic);
    assert!(matches!(
        xz_decode(&bad_ipad, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // 6. Trailing garbage byte inside a valid LZMA2 compressed chunk (`rc.pos != comp.len()`).
    let mut chunk = lzma2_encode(b"lzma2-trailing-byte-check-0123456789");
    let csize = u16::from_be_bytes([chunk[3], chunk[4]]) + 1;
    chunk[3..5].copy_from_slice(&csize.to_be_bytes());
    let end_mark = chunk.len() - 1;
    chunk.insert(end_mark, 0x42);
    assert!(matches!(
        lzma2_decode_with_consumed(&chunk, 128, &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
}

#[test]
fn lzma2_internal_state_and_truncation_paths() {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        ..lim
    };
    for bad_l2 in [
        &[0x02, 0, 0, b'x', 0][..],
        &[0x05, 0],
        &[0x80, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
        &[0x01, 0, 0, b'a', 0x80, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
        &[0xe0, 0, 0, 0, 4, 225, 0, 0, 0, 0, 0, 0],
        &[0xe0, 0, 0, 0, 4, 13, 0, 0, 0, 0, 0, 0],
        &[0xe0, 0, 0, 0, 4, 0x5d, 1, 0, 0, 0, 0, 0],
        &[0xe0, 0, 0, 0, 2, 0x5d, 0, 0, 0, 0],
        &[0xe0, 0, 0, 0, 4, 0x5d, 0, 0xff, 0xff, 0xff, 0xff, 0],
        &[0xe0, 0, 0, 0, 5, 0x5d, 0, 0, 0, 0, 0, 1, 0],
        &[0xe0, 0, 0, 0, 4, 0x5d, 0, 0, 0, 0, 1, 0],
        &[0xe0, 0, 0, 0, 4, 0x5d, 0, 0x80, 0, 0, 0, 0],
        &[],
        &[0x01],
        &[0x01, 0, 5, b'a'],
        &[0xe0, 0],
        &[0xe0, 0, 0, 0, 4],
        &[0xe0, 0, 0, 0, 9, 0x5d, 0, 0, 0, 0],
    ] {
        assert!(lzma2_decode_with_consumed(bad_l2, 64, &lim).is_err());
    }
    let rep = b"a\0\0\0a\0\0\0a\0\0\0a\0\0\0a\0\0\0a\0\0\0a\0\0\0a\0\0\0";
    let enc = lzma2_encode(rep);
    assert!(lzma2_decode_with_consumed(&enc, 64, &tiny).is_err());
    for cut in 0..enc.len() {
        assert!(lzma2_decode_with_consumed(&enc[..cut], 64, &lim).is_err());
    }
    let mut two = enc.clone();
    two.pop();
    let mut second = enc;
    if second.len() > 6 && second[0] >= 0xe0 {
        second[0] = (second[0] & 0x1f) | 0xa0;
        second.remove(5);
        two.extend_from_slice(&second);
        let exp = [rep.as_slice(), rep.as_slice()].concat();
        assert_eq!(
            lzma2_decode_with_consumed(&two, 128, &lim).map(|r| r.0),
            Ok(exp)
        );
    }
    let mut varied = Vec::new();
    for i in 0_u32..64 {
        varied.extend_from_slice(format!("seg-{i:02}-ABCD-0123456789-EFGH-{i:02}\n").as_bytes());
    }
    if let Ok(mut child) = std::process::Command::new("/usr/bin/xz")
        .args(["-c", "--check=none"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
    {
        if let Some(mut stdin) = child.stdin.take() {
            let _ = std::io::Write::write_all(&mut stdin, &varied);
        }
        if let Ok(out) = child.wait_with_output()
            && out.stdout.len() > 36
        {
            let bh_len = (usize::from(out.stdout[12]) + 1) * 4;
            let lz_body = &out.stdout[12 + bh_len..];
            assert_eq!(
                lzma2_decode_with_consumed(lz_body, 1024, &lim).map(|r| r.0),
                Ok(varied)
            );
            for cut in 0..lz_body.len().min(200) {
                let _ = lzma2_decode_with_consumed(&lz_body[..cut], 1024, &lim);
            }
        }
    }
}
