//! Families 7 & 8 (40 programs): `#129` safe SWAR archive & CRC32 codecs:
//! - Family 7 (20 programs): CRC32 IEEE across `0..=65` byte lengths (slicing-by-8
//!   boundaries) cross-checked bit-for-bit against `zed_rt::codec_archive::crc32_ieee`.
//! - Family 8 (20 programs): DEFLATE/GZIP/ZIP/TAR roundtrips + overlapping LZ77 matches
//!   (`dist = 1, 2, 3, < len`) across 4-way Zed + `zed_rt::codec_archive`.

use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveLimits, ZipMethod, crc32_ieee, deflate_raw, gzip_decode, gzip_encode,
    inflate_raw, tar_decode_auto, tar_encode, zip_decode, zip_encode,
};

use super::harness::TestRes;
use super::prng::{FuzzProgram, Rng, fmt_bytes_expr, fmt_int_array};

/// Slicing-by-8 boundary lengths spanning `0..=65`.
const CRC_LENGTHS: [usize; 20] = [
    0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 47, 48, 56, 64, 65,
];

/// Family 7 (20 programs): CRC32 IEEE across `0..=65` byte lengths hitting every
/// slicing-by-8 boundary, cross-checking pure-Zed 4-way bit-for-bit against
/// `zed_rt::codec_archive::crc32_ieee`.
pub fn gen_family7_swar_crc32_lengths(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for (idx, &len) in CRC_LENGTHS.iter().enumerate() {
        let mut payload = Vec::with_capacity(len);
        for _ in 0..len {
            payload.push((rng.next_u64() & 0xFF) as u8);
        }
        let expected_crc = crc32_ieee(&payload);
        let arr_lit = fmt_int_array(&payload);
        let src = format!(
            r#"local u32_mask() -> int = 4294967295;

crc32_ieee_zed(bs: [int]) -> int = {{
  c = loop {{
    initial .i = 0;
    initial .crc = u32_mask();
    while i < bs.len;
    b = bs[i] else #outOfBounds -> 0;
    step = loop {{
      initial .bit = 0;
      initial .x = bitXor(crc, bitAnd(b, 255));
      while bit < 8;
      x' = if bitAnd(x, 1) != 0 {{ bitXor(shr(x, 1), 3988292384) }} else {{ shr(x, 1) }};
      bit' = bit + 1;
    }}.x;
    crc' = step;
    i' = i + 1;
  }}.crc;
  bitAnd(bitXor(c, u32_mask()), u32_mask())
}};

main() -> (int, int, bool) {{
  bs = {arr_lit};
  got = crc32_ieee_zed(bs);
  (bs.len, got, got == {expected_crc})
}}
"#
        );
        out.push(FuzzProgram {
            tag: format!("w10_f7_crc32_len{len:02}_{idx:02}"),
            category: "f7_swar_crc32_lengths",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: Some(format!("tuple:(int:{len},int:{expected_crc},bool:true)")),
        });
    }
    out
}

/// Builds a payload engineered to trigger overlapping LZ77 backreferences
/// (`dist = 1`, `dist = 2`, `dist = 3`, and `dist < len`).
fn build_lz77_payload(idx: usize, rng: &mut Rng) -> Vec<u8> {
    let mut buf = Vec::new();
    match idx % 4 {
        0 => {
            // dist = 1 run-length overlap (e.g. 'A' x 48 + marker + 'Z' x 32).
            let c0 = b'A' + (idx as u8 % 20);
            let c1 = b'a' + (idx as u8 % 20);
            buf.extend(std::iter::repeat_n(c0, 32 + (idx % 17)));
            buf.push(b':');
            buf.extend(std::iter::repeat_n(c1, 24 + (idx % 13)));
        }
        1 => {
            // dist = 2 alternating pair overlap.
            let p0 = b'X';
            let p1 = b'0' + (idx as u8 % 10);
            for _ in 0..(20 + (idx % 11)) {
                buf.push(p0);
                buf.push(p1);
            }
        }
        2 => {
            // dist = 3 repeating triple overlap.
            let pat = *b"Zed";
            for _ in 0..(16 + (idx % 9)) {
                buf.extend_from_slice(&pat);
            }
        }
        _ => {
            // dist = 5 < len = 25 self-overlapping periodic pattern + random tail.
            let pat = [b'w', b'a', b'v', b'e', b'0' + (idx as u8 % 10)];
            for _ in 0..8 {
                buf.extend_from_slice(&pat);
            }
            for _ in 0..12 {
                buf.push(b'a' + (rng.next_u64() % 26) as u8);
            }
        }
    }
    buf
}

/// Family 8 (20 programs): GZIP, ZIP (`vfsRead`), and TAR roundtrips on LZ77
/// overlapping-match payloads (`dist = 1, 2, 3, < len`) verified 4-way.
pub fn gen_family8_swar_archive_roundtrips(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let payload = build_lz77_payload(idx, rng);
        let bytes_expr = fmt_bytes_expr(&payload);
        let len = payload.len();
        let src = match idx % 3 {
            0 => format!(
                r#"main() -> (int, int, bool) {{
  raw = {bytes_expr};
  gz = gzip().encode(raw) else _ -> Bytes();
  dec = gzip().decode(gz) else _ -> Bytes();
  (raw.len, dec.len, dec == raw && gz.len > 0)
}}
"#
            ),
            1 => format!(
                r#"main() -> (int, int, bool) {{
  raw = {bytes_expr};
  z = zipArchive().encode([("item_{idx}.bin", 0, raw)]) else _ -> Bytes();
  raw_got = vfsRead(z, "item_{idx}.bin");
  got = if raw_got is Bytes {{ raw_got }} else {{ Bytes() }};
  (raw.len, got.len, got == raw && z.len > 0)
}}
"#
            ),
            _ => format!(
                r#"main() -> (int, int, bool) {{
  raw = {bytes_expr};
  t = tar().encode([("entry_{idx}.dat", 0, raw)]) else _ -> Bytes();
  gz = gzip().encode(t) else _ -> Bytes();
  un_gz = gzip().decode(gz) else _ -> Bytes();
  raw_got = vfsRead(un_gz, "entry_{idx}.dat");
  got = if raw_got is Bytes {{ raw_got }} else {{ Bytes() }};
  (raw.len, got.len, got == raw && un_gz == t)
}}
"#
            ),
        };
        out.push(FuzzProgram {
            tag: format!("w10_f8_archive_lz77_{idx:02}"),
            category: "f8_swar_deflate_gzip_zip_tar",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: Some(format!("tuple:(int:{len},int:{len},bool:true)")),
        });
    }
    out
}

/// Directly verifies `zed_rt::codec_archive` CRC32 across EVERY length `0..=65` and
/// DEFLATE/GZIP/ZIP/TAR roundtrips with overlapping LZ77 matches (`dist = 1, 2, 3, < len`).
pub fn verify_rt_swar_archive_exhaustively() -> TestRes {
    // 1. Exhaustive 0..=65 byte CRC32 slicing-by-8 vs reference bit-by-bit CRC32.
    let mut rng = Rng::new(0xC3C3_2026_0000_0001);
    for len in 0..=65usize {
        let data: Vec<u8> = (0..len).map(|_| (rng.next_u64() & 0xFF) as u8).collect();
        let fast = crc32_ieee(&data);
        let mut ref_crc = 0xFFFF_FFFFu32;
        for &b in &data {
            ref_crc ^= u32::from(b);
            for _ in 0..8 {
                if (ref_crc & 1) != 0 {
                    ref_crc = (ref_crc >> 1) ^ 0xEDB8_8320;
                } else {
                    ref_crc >>= 1;
                }
            }
        }
        ref_crc ^= 0xFFFF_FFFF;
        assert_eq!(fast, ref_crc, "CRC32 slicing-by-8 mismatch at len={len}");
    }

    // 2. Raw DEFLATE / GZIP / ZIP / TAR roundtrips on overlapping LZ77 payloads.
    let limits = ArchiveLimits::default();
    let payloads: [Vec<u8>; 4] = [
        vec![b'A'; 256],              // dist = 1
        b"XY".repeat(128),            // dist = 2
        b"123".repeat(90),            // dist = 3
        b"zedpl_overlap_".repeat(32), // dist = 14 < len
    ];
    for (i, payload) in payloads.iter().enumerate() {
        let def = deflate_raw(payload);
        let inf = inflate_raw(&def, &limits)?;
        assert_eq!(&inf, payload, "raw DEFLATE/INFLATE mismatch case {i}");

        let gz = gzip_encode(payload);
        let ungz = gzip_decode(&gz, &limits)?;
        assert_eq!(&ungz, payload, "GZIP mismatch case {i}");

        let entries = vec![ArchiveEntry::file(format!("lz_{i}.bin"), payload.clone())];
        let z = zip_encode(&entries, ZipMethod::Deflate)?;
        assert_eq!(zip_decode(&z, &limits)?, entries, "ZIP mismatch case {i}");

        let t = tar_encode(&entries)?;
        assert_eq!(
            tar_decode_auto(&gzip_encode(&t), &limits)?,
            entries,
            "TAR.GZ mismatch case {i}"
        );
    }
    Ok(())
}
