//! Categories 7 & 8 (40 programs):
//! - Cat 7 (20): Invalid UTF-8 rejection (`utf8Text` strict vs `utf8TextReplace` lossy),
//!   lone continuations, invalid lead bytes `0xC0`/`0xC1`/`0xF5..=0xFF`, overlong 2/3/4-byte,
//!   UTF-16 surrogates `U+D800..=U+DFFF`, `> U+10FFFF`, truncated multibyte, crossing `14 -> 15`.
//! - Cat 8 (20): Composed codec stacks (`lengthPrefixed`, `fixedSize`, `delimited`, `hex`,
//!   `base64`, `lines`, `csv`, `escaped`) and multi-layer `else` error restitution.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

pub fn generate_utf8_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let invalid_vectors: [(&str, &[u8]); 12] = [
        ("lone_cont_80", &[0x80]),
        ("lone_cont_bf", &[0xBF]),
        ("invalid_c0", &[0xC0, 0xAF]),
        ("invalid_c1", &[0xC1, 0xBF]),
        ("overlong_3b", &[0xE0, 0x80, 0xAF]),
        ("overlong_4b", &[0xF0, 0x80, 0x80, 0xAF]),
        ("surrogate_d800", &[0xED, 0xA0, 0x80]),
        ("surrogate_dfff", &[0xED, 0xBF, 0xBF]),
        ("above_10ffff", &[0xF4, 0x90, 0x80, 0x80]),
        ("trunc_2b", &[0xC2]),
        ("trunc_3b", &[0xE2, 0x82]),
        ("trunc_4b", &[0xF0, 0x9F, 0x9A]),
    ];
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c7_utf8_{idx:02}");
        let src = if let Some(&(_name, bad)) = invalid_vectors.get(idx) {
            gen_utf8_invalid_reject(rng, bad, idx)
        } else if idx < 16 {
            gen_utf8_boundary_14_15(rng, idx)
        } else {
            gen_utf8_valid_roundtrip(rng, idx)
        };
        out.push(FuzzProgram {
            tag,
            category: "utf8_validation",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_utf8_invalid_reject(rng: &mut SeedRng, bad: &[u8], idx: usize) -> String {
    let prefix_len = rng.range_usize(0, 15);
    let mut raw = Vec::with_capacity(prefix_len + bad.len() + 2);
    for i in 0..prefix_len {
        raw.push(b'a' + ((i + idx) % 26) as u8);
    }
    raw.extend_from_slice(bad);
    raw.push(b'z');
    let lit = fmt_bytes_lit(&raw);
    format!(
        r#"
main() -> (bool, int, int) {{
  raw = {lit};
  strict_res = utf8Text().decode(raw) else #badEncoding(_) -> "REJECTED", #invalid -> "REJECTED";
  err_pos = match utf8Text().decode(raw) {{
    #badEncoding(info) -> info[0],
    _ -> -1,
  }};
  lossy = utf8TextReplace().decode(raw) else #badEncoding(_) -> "", #invalid -> "";
  (strict_res == "REJECTED", err_pos, lossy.byte_len)
}}
"#
    )
}

fn gen_utf8_boundary_14_15(rng: &mut SeedRng, idx: usize) -> String {
    let bad_byte: u8 = match idx % 4 {
        0 => 0xFF,
        1 => 0xFE,
        2 => 0xF5,
        _ => 0x80,
    };
    let good14: Vec<u8> = (0..14).map(|i| b'A' + ((i + idx) % 26) as u8).collect();
    let mut bad14 = good14.clone();
    bad14[13] = bad_byte;
    let mut bad15 = good14.clone();
    bad15.push(bad_byte);
    let tail = rng.range_u64(65, 90) as u8;
    let mut good15 = good14.clone();
    good15.push(tail);
    let l_g14 = fmt_bytes_lit(&good14);
    let l_b14 = fmt_bytes_lit(&bad14);
    let l_b15 = fmt_bytes_lit(&bad15);
    let l_g15 = fmt_bytes_lit(&good15);
    format!(
        r#"
main() -> (bool, bool, bool, bool) {{
  s_g14 = utf8Text().decode({l_g14}) else #badEncoding(_) -> "", #invalid -> "";
  s_b14 = utf8Text().decode({l_b14}) else #badEncoding(_) -> "BAD14", #invalid -> "BAD14";
  s_b15 = utf8Text().decode({l_b15}) else #badEncoding(_) -> "BAD15", #invalid -> "BAD15";
  s_g15 = utf8Text().decode({l_g15}) else #badEncoding(_) -> "", #invalid -> "";
  (s_g14.byte_len == 14, s_b14 == "BAD14", s_b15 == "BAD15", s_g15.byte_len == 15)
}}
"#
    )
}

fn gen_utf8_valid_roundtrip(rng: &mut SeedRng, idx: usize) -> String {
    // Mix valid 1-byte, 2-byte (U+00E9), 3-byte (U+20AC), 4-byte (U+1F680) UTF-8 bytes.
    let mut raw = Vec::new();
    let w = rng.ascii_word_range(2, 10);
    raw.extend_from_slice(w.as_bytes());
    if idx % 2 == 0 {
        raw.extend_from_slice(&[0xC3, 0xA9]); // é
        raw.extend_from_slice(&[0xE2, 0x82, 0xAC]); // €
    } else {
        raw.extend_from_slice(&[0xF0, 0x9F, 0x9A, 0x80]); // 🚀
        raw.extend_from_slice(&[0xC2, 0xA2]); // ¢
    }
    let lit = fmt_bytes_lit(&raw);
    format!(
        r#"
main() -> (bool, int, int) {{
  raw = {lit};
  s = utf8Text().decode(raw) else #badEncoding(_) -> "", #invalid -> "";
  re = utf8Text().encode(s) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  (re == raw, s.len, s.byte_len)
}}
"#
    )
}

pub fn generate_composed_restitution_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c8_compose_else_{idx:02}");
        let src = match idx % 4 {
            0 => gen_compose_hex_base64(rng),
            1 => gen_compose_framed_int(rng, idx),
            2 => gen_compose_text_lines_escaped(rng),
            _ => gen_nested_else_restitution(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "composed_restitution",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_compose_hex_base64(rng: &mut SeedRng) -> String {
    let raw = fmt_bytes_lit(&rng.bytes_vec_range(3, 20));
    format!(
        r#"
main() -> (bool, bool, bool) {{
  raw = {raw};
  h_enc = bin_hex().encode(raw) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  h_dec = bin_hex().decode(h_enc) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  b_enc = bin_base64().encode(raw) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  b_dec = bin_base64().decode(b_enc) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  bad_h = bin_hex().decode(Bytes(90, 90)) else #badEncoding(_) -> Bytes(1, 2), #invalid -> Bytes(1, 2);
  (h_dec == raw, b_dec == raw, bad_h == Bytes(1, 2))
}}
"#
    )
}

fn gen_compose_framed_int(rng: &mut SeedRng, idx: usize) -> String {
    let val = rng.range_u64(0, 65535);
    let e = if idx % 2 == 0 { "#big" } else { "#little" };
    format!(
        r#"
main() -> (int, int, bool) {{
  stack = bin_length_prefixed(#w2, {e}).then(bin_u16({e}));
  wire = stack.encode({val}) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  ok_v = stack.decode(wire) else #badEncoding(_) -> -1, #invalid -> -1;
  bad_v = stack.decode(Bytes(0, 5, 1)) else #badEncoding(_) -> -42, #invalid -> -42;
  (ok_v, bad_v, ok_v == {val} && bad_v == -42 && wire.len == 4)
}}
"#
    )
}

fn gen_compose_text_lines_escaped(rng: &mut SeedRng) -> String {
    let a = rng.ascii_word(4);
    let b = rng.ascii_word(5);
    format!(
        r#"
main() -> (bool, int, bool) {{
  src = "{a}\\n{b}";
  esc = escaped().encode(src) else #badEncoding(_) -> "", #invalid -> "";
  unesc = escaped().decode(esc) else #badEncoding(_) -> "", #invalid -> "";
  stack = utf8Text().then(lines());
  wire = stack.encode(["{a}", "{b}"]) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  rows = stack.decode(wire) else #badEncoding(_) -> [], #invalid -> [];
  bad_esc = escaped().decode("bad\\q") else #badEncoding(_) -> "FALLBACK", #invalid -> "FALLBACK";
  (unesc == src, rows.len, bad_esc == "FALLBACK")
}}
"#
    )
}

fn gen_nested_else_restitution(rng: &mut SeedRng, idx: usize) -> String {
    let k = rng.range_u64(1, 250);
    let m = rng.range_u64(1, 50000);
    let e = if idx % 2 == 0 { "#big" } else { "#little" };
    format!(
        r#"
struct MiniHdr grammar {{
  k: u8
  m: u16 with endian({e})
}}

local decode_or_custom(raw: Bytes) -> int | #tooShort | #badUtf8 {{
  if raw.len < 3 {{ #tooShort }} else {{
    h = MiniHdr.parseBytes(raw.slice(0, 3)) else #syntaxError(_) -> MiniHdr(k: 0, m: 0);
    tail = raw.slice(3, raw.len);
    txt = utf8Text().decode(tail) else #badEncoding(_) -> "", #invalid -> "";
    if tail.len > 0 && txt.byte_len == 0 {{ #badUtf8 }} else {{ h.k * 1000 + h.m + txt.byte_len }}
  }}
}}

main() -> (int, int, int) {{
  hdr = MiniHdr(k: {k}, m: {m}).serializeBytes;
  good = hdr ++ Bytes(111, 107);
  bad_u = hdr ++ Bytes(255, 254);
  r1 = decode_or_custom(good) else #tooShort -> -1, #badUtf8 -> -2;
  r2 = decode_or_custom(bad_u) else #tooShort -> -1, #badUtf8 -> -2;
  r3 = decode_or_custom(Bytes(1)) else #tooShort -> -1, #badUtf8 -> -2;
  (r1, r2, r3)
}}
"#
    )
}
