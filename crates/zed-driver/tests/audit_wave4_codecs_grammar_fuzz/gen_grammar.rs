//! Categories 1 & 2 (40 programs):
//! - Cat 1 (20): `struct ... grammar` binary parsers & serializers (`u8`/`u16`/`u32`/`u64`,
//!   mixed `#big`/`#little`, inline `<= 14 B` SmallBytes vs heap `>= 15 B`, truncated & trailing
//!   bytes `#syntaxError` restitution via `else` and `match`).
//! - Cat 2 (20): `struct ... grammar` text parsers & serializers (literals, nested choices,
//!   delimited sequences, lossless double round-trip, malformed text `#syntaxError` restitution).

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

pub fn generate_binary_grammar_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c1_bingram_{idx:02}");
        let src = match idx % 5 {
            0 => gen_bingram_small_14b(rng, idx),
            1 => gen_bingram_heap_15b_plus(rng, idx),
            2 => gen_bingram_truncated_else(rng, idx),
            3 => gen_bingram_loop_roundtrip(rng, idx),
            _ => gen_bingram_nested_with(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "binary_grammar",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_bingram_small_14b(rng: &mut SeedRng, idx: usize) -> String {
    let e1 = if idx % 2 == 0 { "#big" } else { "#little" };
    let e2 = if idx % 2 == 0 { "#little" } else { "#big" };
    let v16 = rng.range_u64(0, 65535);
    let v32 = rng.range_u64(0, 0xFFFF_FFFF);
    let v64 = rng.range_u64(0, 0x0FFF_FFFF_FFFF_FFFF);
    format!(
        r#"
struct Pkt14 grammar {{
  a: u16 with endian({e1})
  b: u32 with endian({e2})
  c: u64 with endian({e1})
}}

main() -> (int, bool, int) {{
  orig = Pkt14(a: {v16}, b: {v32}, c: {v64});
  wire = orig.serializeBytes;
  dec = Pkt14.parseBytes(wire) else #syntaxError(_) -> Pkt14(a: 0, b: 0, c: 0);
  ok = dec.a == orig.a && dec.b == orig.b && dec.c == orig.c && wire.len == 14;
  b0 = wire[0] else #outOfBounds -> -1;
  b13 = wire[13] else #outOfBounds -> -1;
  (wire.len, ok, b0 * 256 + b13)
}}
"#
    )
}

fn gen_bingram_heap_15b_plus(rng: &mut SeedRng, idx: usize) -> String {
    let e1 = if idx % 2 == 0 { "#big" } else { "#little" };
    let e2 = if idx % 2 == 0 { "#little" } else { "#big" };
    let t = rng.range_u64(0, 255);
    let f = rng.range_u64(0, 65535);
    let l = rng.range_u64(0, 0xFFFF_FFFF);
    let ts = rng.range_u64(0, 0x0FFF_FFFF_FFFF_FFFF);
    format!(
        r#"
struct Hdr15 grammar {{
  tag: u8
  flags: u16 with endian({e1})
  len: u32 with endian({e2})
  ts: u64 with endian({e1})
}}

main() -> (int, bool, int) {{
  h = Hdr15(tag: {t}, flags: {f}, len: {l}, ts: {ts});
  raw = h.serializeBytes;
  dec = match Hdr15.parseBytes(raw) {{
    #syntaxError(_) -> Hdr15(tag: 0, flags: 0, len: 0, ts: 0),
    v -> v,
  }};
  re = dec.serializeBytes;
  ok = re == raw && dec.tag == {t} && dec.flags == {f} && dec.len == {l} && dec.ts == {ts};
  tail = raw[14] else #outOfBounds -> -1;
  (raw.len, ok, tail)
}}
"#
    )
}

fn gen_bingram_truncated_else(rng: &mut SeedRng, idx: usize) -> String {
    let trunc_len = rng.range_usize(0, 6);
    let short = fmt_bytes_lit(&rng.bytes_vec(trunc_len));
    let extra = fmt_bytes_lit(&rng.bytes_vec(9));
    let a = rng.range_u64(1, 250);
    let b = rng.range_u64(1, 60000);
    let c = rng.range_u64(1, 1_000_000);
    let e = if idx % 2 == 0 { "#big" } else { "#little" };
    format!(
        r#"
struct Rec7 grammar {{
  k: u8
  m: u16 with endian({e})
  v: u32 with endian({e})
}}

main() -> (int, int, bool) {{
  good = Rec7(k: {a}, m: {b}, v: {c}).serializeBytes;
  ok_dec = Rec7.parseBytes(good) else #syntaxError(_) -> Rec7(k: 0, m: 0, v: 0);
  tr_dec = Rec7.parseBytes({short}) else #syntaxError(_) -> Rec7(k: 99, m: 88, v: 77);
  ex_hit = match Rec7.parseBytes({extra}) {{
    #syntaxError(_) -> 1,
    _ -> 0,
  }};
  (tr_dec.k * 100 + tr_dec.m, ex_hit, ok_dec.k == {a} && ok_dec.m == {b} && ok_dec.v == {c})
}}
"#
    )
}

fn gen_bingram_loop_roundtrip(rng: &mut SeedRng, idx: usize) -> String {
    let iters = rng.range_u64(8, 24);
    let base = rng.range_u64(1, 500);
    let e = if idx % 2 == 0 { "#little" } else { "#big" };
    format!(
        r#"
struct Cell10 grammar {{
  id: u16 with endian({e})
  val: u64 with endian({e})
}}

main() -> int = loop i {{
  initial .acc = 0;
  while i < {iters};
  wire = Cell10(id: i + {base}, val: i * 131 + {base}).serializeBytes;
  dec = Cell10.parseBytes(wire) else #syntaxError(_) -> Cell10(id: 0, val: 0);
  acc' = (acc + dec.id + (dec.val mod 997)) mod 1000003;
}}.acc;
"#
    )
}

fn gen_bingram_nested_with(rng: &mut SeedRng, idx: usize) -> String {
    let v1 = rng.range_u64(1, 50000);
    let v2 = rng.range_u64(1, 50000);
    let e = if idx % 2 == 0 { "#big" } else { "#little" };
    format!(
        r#"
struct Inner4 grammar {{
  x: u32 with endian({e})
}}
struct Boxed {{
  inner: Inner4,
}}

ser_inner(p: Inner4) -> Bytes = p.serializeBytes();

main() -> (bool, int) {{
  b1 = Boxed(inner: Inner4(x: {v1}));
  updated = b1.inner with {{ x = {v2} }};
  w = ser_inner(updated);
  d = Inner4.parseBytes(w) else #syntaxError(_) -> Inner4(x: 0);
  (d.x == {v2} && w.len == 4, d.x)
}}
"#
    )
}

pub fn generate_text_grammar_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w4_c2_txtgram_{idx:02}");
        let src = match idx % 4 {
            0 => gen_txtgram_choice_rt(rng, idx),
            1 => gen_txtgram_nested_choice(rng, idx),
            2 => gen_txtgram_kv_pair(rng, idx),
            _ => gen_txtgram_malformed_else(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "text_grammar",
            source: src,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_txtgram_choice_rt(rng: &mut SeedRng, _idx: usize) -> String {
    let a = rng.ascii_word(3);
    let b = rng.ascii_word(4);
    let c = rng.ascii_word(5);
    format!(
        r#"
struct TokChoice grammar {{
  tok: ("{a}" | "{b}" | "{c}")
}}

rt(s: Utf8String) -> int {{
  out = match TokChoice.parseText(s) {{
    #syntaxError(_) -> "",
    v -> TokChoice.serializeText(v),
  }};
  if out == s {{ 1 }} else {{ 0 }}
}}

main() -> int =
  rt("{a}") * 1000 + rt("{b}") * 100 + rt("{c}") * 10 + rt("nope_{a}");
"#
    )
}

fn gen_txtgram_nested_choice(rng: &mut SeedRng, _idx: usize) -> String {
    let t0 = rng.ascii_word(2);
    let t1 = rng.ascii_word(3);
    let t2 = rng.ascii_word(4);
    let t3 = rng.ascii_word(5);
    format!(
        r#"
struct DeepChoice grammar {{
  item: ("{t0}" | ("{t1}" | ("{t2}" | "{t3}")))
}}

rt2(s: Utf8String) -> int {{
  p1 = DeepChoice.parseText(s) else #syntaxError(_) -> DeepChoice(item: "{t0}");
  s1 = DeepChoice.serializeText(p1);
  p2 = DeepChoice.parseText(s1) else #syntaxError(_) -> DeepChoice(item: "{t0}");
  s2 = DeepChoice.serializeText(p2);
  if s1 == s && s2 == s {{ 1 }} else {{ 0 }}
}}

main() -> int = rt2("{t0}") * 8 + rt2("{t1}") * 4 + rt2("{t2}") * 2 + rt2("{t3}");
"#
    )
}

fn gen_txtgram_kv_pair(rng: &mut SeedRng, idx: usize) -> String {
    let k1 = rng.ascii_word(3);
    let k2 = rng.ascii_word(4);
    let v1 = rng.ascii_word(3);
    let v2 = rng.ascii_word(4);
    let sep = if idx % 2 == 0 { "=" } else { ":" };
    format!(
        r#"
struct KvPair grammar {{
  key: ("{k1}" | "{k2}") "{sep}" val: ("{v1}" | "{v2}")
}}

check_kv(inp: Utf8String) -> int {{
  out = match KvPair.parseText(inp) {{
    #syntaxError(_) -> "",
    v -> KvPair.serializeText(v),
  }};
  if out == inp {{ 1 }} else {{ 0 }}
}}

main() -> int =
  check_kv("{k1}{sep}{v1}") * 100
  + check_kv("{k2}{sep}{v2}") * 10
  + check_kv("{k1}{sep}bad");
"#
    )
}

fn gen_txtgram_malformed_else(rng: &mut SeedRng, _idx: usize) -> String {
    let w1 = rng.ascii_word(3);
    let w2 = rng.ascii_word(3);
    let bad = rng.ascii_word(6);
    format!(
        r#"
struct TaggedText grammar {{
  hdr: ("{w1}" | "{w2}") "-" body: ("ok" | "err")
}}

parse_or_default(s: Utf8String) -> Utf8String {{
  v = TaggedText.parseText(s) else #syntaxError(_) -> TaggedText(hdr: "{w1}", body: "err");
  TaggedText.serializeText(v)
}}

main() -> (Utf8String, Utf8String, Utf8String) = (
  parse_or_default("{w2}-ok"),
  parse_or_default("{bad}"),
  parse_or_default("")
);
"#
    )
}
