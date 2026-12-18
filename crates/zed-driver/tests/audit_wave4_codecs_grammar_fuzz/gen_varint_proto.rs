//! Categories 5 & 6 (40 programs):
//! - Cat 5 (20): Varint edge cases (`0`, `127`, `128`, `16384`, `i64::MAX`, `i64::MIN`,
//!   truncated/overlong varints, `bin_uleb128`, `bin_sleb128`, zigzag, protobuf wire framing).
//! - Cat 6 (20): `RopeConcat` `++` on `Bytes` & `Utf8String` (left/right skewed, balanced
//!   binary merge, multibyte UTF-8, shared/aliased reuse under `ZED_RT_ASSERT_UNIQUE=1`).

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

pub fn generate_varint_proto_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    let edge_u: [u64; 10] = [
        0,
        1,
        127,
        128,
        16383,
        16384,
        16385,
        2_097_151,
        2_097_152,
        9_223_372_036_854_775_807,
    ];
    for idx in 0..20 {
        let tag = format!("w4_c5_varint_proto_{idx:02}");
        let src = match idx % 5 {
            0 => gen_uleb_edge(edge_u[idx / 2], edge_u[(idx / 2 + 5) % edge_u.len()]),
            1 => gen_sleb_and_i64_minmax(rng, idx),
            2 => gen_truncated_overlong_varints(idx),
            3 => gen_protobuf_wire_frame(rng, idx),
            _ => gen_zigzag_and_sizes(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "varint_protobuf",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_uleb_edge(v1: u64, v2: u64) -> String {
    format!(
        r#"
main() -> (int, int, int, int, bool) {{
  e1 = bin_uleb128().encode({v1}) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  e2 = bin_uleb128().encode({v2}) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  d1 = bin_uleb128().decode(e1) else #badEncoding(_) -> -1, #invalid -> -1;
  d2 = bin_uleb128().decode(e2) else #badEncoding(_) -> -2, #invalid -> -2;
  ok = d1 == {v1} && d2 == {v2} && e1.len == bin_uleb128_size({v1}) && e2.len == bin_uleb128_size({v2});
  (d1, d2, e1.len, e2.len, ok)
}}
"#
    )
}

fn gen_sleb_and_i64_minmax(rng: &mut SeedRng, idx: usize) -> String {
    let signed_edges: [i64; 4] = [-1, -64, -65, -8192];
    let s1 = signed_edges[idx % signed_edges.len()];
    let r = (rng.range_u64(1, 500_000) as i64) * if idx % 2 == 0 { -1 } else { 1 };
    format!(
        r#"
main() -> (bool, bool, bool, bool, int) {{
  i64_max = 9223372036854775807;
  i64_min = -9223372036854775807 - 1;
  e_max = bin_sleb128().encode(i64_max) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  e_min = bin_sleb128().encode(i64_min) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  e_s1 = bin_sleb128().encode({s1}) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  e_r = bin_sleb128().encode({r}) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  d_max = bin_sleb128().decode(e_max) else #badEncoding(_) -> 0, #invalid -> 0;
  d_min = bin_sleb128().decode(e_min) else #badEncoding(_) -> 0, #invalid -> 0;
  d_s1 = bin_sleb128().decode(e_s1) else #badEncoding(_) -> 0, #invalid -> 0;
  d_r = bin_sleb128().decode(e_r) else #badEncoding(_) -> 0, #invalid -> 0;
  (d_max == i64_max, d_min == i64_min, d_s1 == {s1}, d_r == {r}, e_max.len + e_min.len)
}}
"#
    )
}

fn gen_truncated_overlong_varints(idx: usize) -> String {
    let cases: [&str; 4] = [
        // Empty, lone continuation, truncated, 10/11-byte overflow, overlong [0x80, 0x00]
        concat!(
            "Bytes(), Bytes(128), Bytes(255, 128), ",
            "Bytes(128, 128, 128, 128, 128, 128, 128, 128, 128, 2), Bytes(128, 0)",
        ),
        concat!(
            "Bytes(), Bytes(129), Bytes(130, 131, 132), ",
            "Bytes(255, 255, 255, 255, 255, 255, 255, 255, 255, 128, 1), Bytes(129, 0)",
        ),
        concat!(
            "Bytes(), Bytes(254), Bytes(128, 128, 128), ",
            "Bytes(128, 128, 128, 128, 128, 128, 128, 128, 128, 64), Bytes(128, 128, 0)",
        ),
        concat!(
            "Bytes(), Bytes(192), Bytes(200, 200), ",
            "Bytes(255, 255, 255, 255, 255, 255, 255, 255, 255, 255), Bytes(255, 0)",
        ),
    ];
    let pick = cases[idx % cases.len()];
    format!(
        r#"
local is_err_u(b: Bytes) -> int = match bin_uleb128().decode(b) {{
  #badEncoding(_) -> 1,
  _ -> 0,
}};

local is_err_s(b: Bytes) -> int = match bin_sleb128().decode(b) {{
  #badEncoding(_) -> 1,
  _ -> 0,
}};

main() -> (int, int) {{
  vecs = [{pick}];
  u_errs = loop i {{
    initial .acc = 0;
    while i < vecs.len;
    b = vecs[i] else #outOfBounds -> Bytes();
    acc' = acc * 2 + is_err_u(b);
  }}.acc;
  s_errs = loop i {{
    initial .acc = 0;
    while i < vecs.len;
    b = vecs[i] else #outOfBounds -> Bytes();
    acc' = acc * 2 + is_err_s(b);
  }}.acc;
  (u_errs, s_errs)
}}
"#
    )
}

fn gen_protobuf_wire_frame(rng: &mut SeedRng, idx: usize) -> String {
    let fnum = rng.range_u64(1, 2048);
    let val = match idx % 3 {
        0 => 127,
        1 => 128,
        _ => rng.range_u64(16384, 1_000_000),
    };
    let payload = fmt_bytes_lit(&rng.bytes_vec_range(4, 18));
    format!(
        r#"
local enc_pb_varint_field(fnum: int, v: int) -> Bytes {{
  tag = shl(fnum, 3);
  t_b = bin_uleb128().encode(tag) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  v_b = bin_uleb128().encode(v) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  t_b ++ v_b
}}

local enc_pb_bytes_field(fnum: int, body: Bytes) -> Bytes {{
  tag = shl(fnum, 3) + 2;
  t_b = bin_uleb128().encode(tag) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  l_b = bin_uleb128().encode(body.len) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  (t_b ++ l_b) ++ body
}}

main() -> (int, int, bool) {{
  f1 = enc_pb_varint_field({fnum}, {val});
  body = {payload};
  f2 = enc_pb_bytes_field({fnum} + 1, body);
  msg = f1 ++ f2;
  slice_body = msg.slice(msg.len - body.len, msg.len);
  (f1.len, msg.len, slice_body == body)
}}
"#
    )
}

fn gen_zigzag_and_sizes(rng: &mut SeedRng) -> String {
    let a = rng.range_u64(0, 100_000) as i64;
    let b = -(rng.range_u64(1, 100_000) as i64);
    format!(
        r#"
main() -> (bool, int, int) {{
  za = bin_zigzag_encode({a});
  zb = bin_zigzag_encode({b});
  da = bin_zigzag_decode(za);
  db = bin_zigzag_decode(zb);
  ea = bin_uleb128().encode(za) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  eb = bin_uleb128().encode(zb) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  ra = bin_uleb128().decode(ea) else #badEncoding(_) -> 0, #invalid -> 0;
  rb = bin_uleb128().decode(eb) else #badEncoding(_) -> 0, #invalid -> 0;
  zra = if ra >= 0 {{ bin_zigzag_decode(ra) }} else {{ 0 }};
  zrb = if rb >= 0 {{ bin_zigzag_decode(rb) }} else {{ 0 }};
  ok = da == {a} && db == {b} && zra == {a} && zrb == {b};
  (ok, ea.len, eb.len)
}}
"#
    )
}

pub fn generate_rope_concat_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c6_ropeconcat_{idx:02}");
        let src = match idx % 4 {
            0 => gen_rope_skewed_bytes(rng),
            1 => gen_rope_balanced_tree_bytes(rng),
            2 => gen_rope_multibyte_utf8_str(rng, idx),
            _ => gen_rope_shared_aliasing(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "rope_concat",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_rope_skewed_bytes(rng: &mut SeedRng) -> String {
    let c0 = fmt_bytes_lit(&rng.bytes_vec_range(1, 6));
    let c1 = fmt_bytes_lit(&rng.bytes_vec_range(1, 6));
    let c2 = fmt_bytes_lit(&rng.bytes_vec_range(1, 6));
    let c3 = fmt_bytes_lit(&rng.bytes_vec_range(1, 6));
    let c4 = fmt_bytes_lit(&rng.bytes_vec_range(1, 6));
    format!(
        r#"
main() -> (int, bool, int) {{
  a = {c0};
  b = {c1};
  c = {c2};
  d = {c3};
  e = {c4};
  left = (((a ++ b) ++ c) ++ d) ++ e;
  right = a ++ (b ++ (c ++ (d ++ e)));
  mid = (a ++ b) ++ (c ++ (d ++ e));
  ok = left == right && right == mid;
  last = left[left.len - 1] else #outOfBounds -> -1;
  (left.len, ok, last)
}}
"#
    )
}

fn gen_rope_balanced_tree_bytes(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(6, 14);
    let step = rng.range_u64(3, 19);
    format!(
        r#"
local join_tree(chunks: [Bytes]) -> Bytes = if chunks.len == 0 {{ Bytes() }} else {{
  fin = loop {{
    initial .cur = chunks;
    while cur.len > 1;
    cur' = loop i {{
      initial .nxt: [Bytes] = [];
      while i * 2 < cur.len;
      a = cur[i * 2] else #outOfBounds -> Bytes();
      nxt' = if i * 2 + 1 < cur.len {{
        nxt.push(a ++ (cur[i * 2 + 1] else #outOfBounds -> Bytes()))
      }} else {{ nxt.push(a) }};
    }}.nxt;
  }}.cur;
  fin[0] else #outOfBounds -> Bytes()
}};

main() -> (int, bool, int) {{
  chunks = for i in 0..<{n} {{ Bytes((i * {step}) mod 256, (i * {step} + 1) mod 256) }};
  tree = join_tree(chunks);
  lin = loop i {{
    initial .acc = Bytes();
    while i < chunks.len;
    acc' = acc ++ (chunks[i] else #outOfBounds -> Bytes());
  }}.acc;
  b_mid = tree[{n}] else #outOfBounds -> -1;
  (tree.len, tree == lin, b_mid)
}}
"#
    )
}

fn gen_rope_multibyte_utf8_str(rng: &mut SeedRng, idx: usize) -> String {
    let w1 = rng.ascii_word_range(3, 9);
    let w2 = rng.ascii_word_range(3, 9);
    let uni = match idx % 3 {
        0 => "caf\\u{00e9}",
        1 => "hello-world",
        _ => "zed-pl-42",
    };
    format!(
        r#"
main() -> (int, int, bool, int) {{
  s1 = "{w1}";
  s2 = "{uni}";
  s3 = "{w2}";
  r_l = (s1 ++ s2) ++ s3;
  r_r = s1 ++ (s2 ++ s3);
  bs = r_l.bytes();
  re = utf8Text().decode(bs) else #badEncoding(_) -> "", #invalid -> "";
  ok = r_l == r_r && re == r_l && bs.len == r_l.byte_len;
  b0 = bs[0] else #outOfBounds -> -1;
  (r_l.len, r_l.byte_len, ok, b0)
}}
"#
    )
}

fn gen_rope_shared_aliasing(rng: &mut SeedRng) -> String {
    let seed_b = fmt_bytes_lit(&rng.bytes_vec_range(5, 16));
    let word = rng.ascii_word_range(5, 12);
    format!(
        r#"
main() -> (int, int, bool) {{
  b = {seed_b};
  b2 = b ++ b;
  b4 = b2 ++ b2;
  b3 = (b ++ b) ++ b;
  s = "{word}";
  s2 = s ++ s;
  s3 = s2 ++ s;
  ok1 = b4.len == b.len * 4 && b3.len == b.len * 3;
  ok = ok1 && b4.slice(0, b.len) == b && s3.byte_len == s.byte_len * 3;
  (b4.len, s3.len, ok)
}}
"#
    )
}
