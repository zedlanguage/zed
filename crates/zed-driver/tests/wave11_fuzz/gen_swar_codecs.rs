//! Categories 1 & 2 (40 programs):
//! - Cat 1 (20): Safe SWAR text codecs (CSV/TSV/escaped/UTF-16/UTF-32/delimited) and
//!   slicing-by-8 CRC32 / DEFLATE / GZIP / TAR / ZIP archive codecs.
//! - Cat 2 (20): `@cryptosafe` hoisted-length guards and SWAR `AsciiOnly` fast paths across
//!   `SmallBytes`/`SmallStr` (0..=14 B), heap `BytesBuf`/`BytesSlice`/`RopeConcat`, UTF-8, and OOB.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

/// Category 1 (20 programs): Safe SWAR text codecs & slicing-by-8 CRC32 / DEFLATE / GZIP / TAR / ZIP.
pub fn generate_swar_crc_deflate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_swar_csv_tsv_program(rng, idx),
            1 => gen_swar_escaped_delim_program(rng, idx),
            2 => gen_gzip_tar_crc_program(rng, idx),
            3 => gen_zip_vfs_deflate_program(rng, idx),
            _ => gen_archive_corrupt_and_utf16_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c1_swar_crc_{idx:02}"),
            category: "cat1_swar_crc_deflate",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_swar_csv_tsv_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(1, 20);
    let w1 = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(6, 24);
    let w2 = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(7, 17);
    let w3 = rng.ascii_word(_rlen);
    let pad = "a".repeat(idx + 5);
    format!(
        r#"main() -> (Any, Any, Any) = {{
  rows = [["{w1},x", "{w2}\"{pad}", "{w3}"], ["é{pad}", "line1\nline2", "ok"]];
  c = csv(#rfc4180);
  t1 = tsv(#ianaEscaped);
  t2 = tsv(#quotedRfc4180);
  c_rt = c.decode(c.encode(rows));
  esc_rows = [["{w1}\t{w2}", "back\\slash_{idx}"], ["{pad}", "{w3}"]];
  t1_rt = t1.decode(t1.encode(esc_rows));
  t2_rt = t2.decode(t2.encode(rows));
  (c_rt, t1_rt, t2_rt)
}};
"#
    )
}

fn gen_swar_escaped_delim_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(7, 25);
    let left = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(8, 22);
    let mid = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(1, 16);
    let right = rng.ascii_word(_rlen);
    let sep_code = [44, 59, 124, 58][idx % 4];
    let sep_ch = match sep_code {
        44 => ",",
        59 => ";",
        124 => "|",
        _ => ":",
    };
    format!(
        r#"main() -> (Any, Any, Any) = {{
  e = escaped();
  raw = "{left}\t{mid}\\n{right}\r\n{idx}";
  e_rt = e.decode(e.encode(raw));
  d = textDelimited({sep_code});
  d_rt = d.decode("{left}{sep_ch}{mid}{sep_ch}{right}");
  ts = tsv(#ianaStrict).decode("{left}\t{mid}\t{right}\n");
  (e_rt, d_rt, ts)
}};
"#
    )
}

fn gen_gzip_tar_crc_program(rng: &mut SeedRng, idx: usize) -> String {
    let rep_len = [0, 7, 8, 15, 16, 31, 32, 64][idx % 8];
    let mut payload = Vec::with_capacity(rep_len + 16);
    let seed_b = (rng.next_byte() % 26) + b'a';
    for j in 0..rep_len {
        payload.push(seed_b.wrapping_add((j % 4) as u8));
    }
    let _rlen = rng.range_usize(8, 36);
    let rand_payload = rng.bytes_vec(_rlen);
    let lit_a = fmt_bytes_lit(&payload);
    let lit_b = fmt_bytes_lit(&rand_payload);
    format!(
        r#"main() -> Any = {{
  entries = [("dir/rep_{idx}.bin", 0, {lit_a}), ("dir/rnd_{idx}.bin", 0, {lit_b})];
  codec = gzip().then(tar());
  wire = codec.encode(entries);
  codec.decode(wire)
}};
"#
    )
}

fn gen_zip_vfs_deflate_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(1, 40);
    let body_a = rng.bytes_vec(_rlen);
    let body_b = vec![b'Z'; rng.range_usize(16, 64)];
    let lit_a = fmt_bytes_lit(&body_a);
    let lit_b = fmt_bytes_lit(&body_b);
    let name_a = format!("a/f{idx}.dat");
    let name_b = format!("b/rep{idx}.dat");
    format!(
        r#"main() -> (Any, Any, Any) = {{
  entries = [("{name_a}", 0, {lit_a}), ("{name_b}", 0, {lit_b})];
  wire = zipArchive().encode(entries);
  (vfsList(wire), vfsRead(wire, "{name_a}"), vfsRead(wire, "{name_b}"))
}};
"#
    )
}

fn gen_archive_corrupt_and_utf16_program(rng: &mut SeedRng, idx: usize) -> String {
    let bad_len = rng.range_usize(1, 12);
    let bad = fmt_bytes_lit(&rng.bytes_vec(bad_len));
    let _rlen = rng.range_usize(8, 24);
    let w = rng.ascii_word(_rlen);
    let endian = if idx % 2 == 0 { "#little" } else { "#big" };
    format!(
        r#"main() -> (Any, Any, Any) = {{
  u16c = utf16Text({endian}, #strict).then(csv(#rfc4180));
  rows = [["{w}", "é🚀"], ["{idx}", "a,b"]];
  u16_rt = u16c.decode(u16c.encode(rows));
  u32_wire = utf32Text({endian}, #strict).encode("{w}é");
  bad_gz = gzip().decode({bad});
  (u16_rt, u32_wire.len, bad_gz)
}};
"#
    )
}

/// Category 2 (20 programs): `@cryptosafe` hoisted lengths & SWAR `AsciiOnly` fast paths.
pub fn generate_cryptosafe_hoist_swar_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_cryptosafe_bytes_str_program(rng, idx),
            1 => gen_swar_ascii_boundary_program(rng, idx),
            2 => gen_hoisted_len_slice_rope_program(rng, idx),
            _ => gen_oob_and_negative_probe_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c2_crypto_swar_{idx:02}"),
            category: "cat2_cryptosafe_hoist_swar",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_cryptosafe_bytes_str_program(rng: &mut SeedRng, idx: usize) -> String {
    let len_b = [0, 7, 8, 14, 15, 16, 24, 32][idx % 8];
    let bytes = fmt_bytes_lit(&rng.bytes_vec(len_b));
    let s_ascii = rng.ascii_word([0, 7, 8, 14, 15, 16, 23, 31][idx % 8]);
    let reps = rng.range_usize(1, 4);
    format!(
        r#"@cryptosafe
cs_scan_bytes(bs: Bytes, reps: int[1..=8]) -> int = loop r {{
  initial .acc = 0;
  while r < reps;
  inner = loop i {{
    initial .s = 0;
    while i < bs.len;
    b = bs[i] else #outOfBounds -> 0;
    s' = (s * 3 + b + bs.len) mod 1000003;
  }}.s;
  acc' = (acc + inner) mod 1000003;
}}.acc;

@cryptosafe
cs_scan_str(s: Utf8String, reps: int[1..=8]) -> int = loop r {{
  initial .acc = 0;
  while r < reps;
  inner = loop i {{
    initial .cnt = 0;
    while i < s.byte_len;
    b = s.byte_at(i) else #outOfBounds -> 0;
    cnt' = (cnt + b + s.byte_len) mod 1000003;
  }}.cnt;
  acc' = (acc + inner) mod 1000003;
}}.acc;

main() -> int = cs_scan_bytes({bytes}, {reps}) + cs_scan_str("{s_ascii}", {reps});
"#
    )
}

fn gen_swar_ascii_boundary_program(rng: &mut SeedRng, idx: usize) -> String {
    let prefix_len = [0, 7, 8, 14, 15, 16, 23, 24][idx % 8];
    let p1 = rng.ascii_word(prefix_len);
    let _rlen = rng.range_usize(8, 24);
    let p2 = rng.ascii_word(_rlen);
    let non_ascii = ["é", "Ω", "日", "🚀"][idx % 4];
    format!(
        r#"scan_str_ascii(s: Utf8String) -> int = loop i {{
  initial .acc = 0;
  while i < s.byte_len;
  b = s.byte_at(i) else #outOfBounds -> 0;
  acc' = if b < 128 {{ acc + b + 1 }} else {{ acc + b * 2 }};
}}.acc;

main() -> int {{
  s_pure = "{p1}{p2}";
  s_mix = "{p1}{non_ascii}{p2}";
  s_rope = "{p1}" ++ "{p2}" ++ "{non_ascii}";
  scan_str_ascii(s_pure) + scan_str_ascii(s_mix) + scan_str_ascii(s_rope)
}}
"#
    )
}

fn gen_hoisted_len_slice_rope_program(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(6, 15);
    let a = fmt_bytes_lit(&rng.bytes_vec(_rlen));
    let _rlen = rng.range_usize(15, 32);
    let b = fmt_bytes_lit(&rng.bytes_vec(_rlen));
    let cut = (idx % 5) + 1;
    format!(
        r#"sum_bytes_hoist(bs: Bytes) -> int = loop i {{
  initial .s = 0;
  while i < bs.len;
  b0 = bs[i] else #outOfBounds -> 0;
  b1 = bs[i + 1] else #outOfBounds -> 0;
  s' = (s + b0 + b1 * 5) mod 1000003;
}}.s;

main() -> int {{
  ba = {a};
  bb = {b};
  cat = ba ++ bb;
  sl = cat.slice({cut}, cat.len - 1);
  sum_bytes_hoist(ba) + sum_bytes_hoist(bb) + sum_bytes_hoist(cat) + sum_bytes_hoist(sl)
}}
"#
    )
}

fn gen_oob_and_negative_probe_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [0, 1, 7, 14, 15, 16, 20][idx % 7];
    let bytes = fmt_bytes_lit(&rng.bytes_vec(n));
    let s = rng.ascii_word(n);
    let neg_i = -((idx % 4) as i64 + 1);
    format!(
        r#"probe_all(bs: Bytes, s: Utf8String) -> int {{
  b_neg = bs[{neg_i}] else #outOfBounds -> 11;
  b_end = bs[bs.len] else #outOfBounds -> 13;
  b_last = bs[bs.len - 1] else #outOfBounds -> 17;
  s_neg = s.byte_at({neg_i}) else #outOfBounds -> 19;
  s_end = s.byte_at(s.byte_len) else #outOfBounds -> 23;
  s_last = s.byte_at(s.byte_len - 1) else #outOfBounds -> 29;
  b_neg + b_end + b_last + s_neg + s_end + s_last + bs.len + s.byte_len
}}

main() -> int = probe_all({bytes}, "{s}");
"#
    )
}
