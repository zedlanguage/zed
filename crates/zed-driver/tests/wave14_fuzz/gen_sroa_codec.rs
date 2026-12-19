//! Families 5 & 6 (40 programs):
//! - Family 5 (`loop_record_sroa` + `interproc_sroa`): Multi-level structs updated
//!   conditionally across `Gamma` inside `Theta`, escaping vs non-escaping copies.
//! - Family 6 (`codec_fuse`): 2-stage and 3-stage binary/text decode pipelines (hex,
//!   RLE, LEB128 varint) fed empty, 1-byte, truncated-mid-varint, and adversarial payloads.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Family 5 (20 programs): Nested loop record SROA & interproc SROA.
pub fn generate_nested_loop_sroa_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f5_nested_sroa_{idx:02}");
        let source = match idx % 4 {
            0 => build_nested_gamma_theta_sroa(rng),
            1 => build_interproc_multilevel_sroa(rng),
            2 => build_escaping_vs_nonescaping_sroa(rng),
            _ => build_two_level_nested_loop_record_sroa(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam5_nested_loop_sroa",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Family 6 (20 programs): Multi-stage `codec_fuse` truncated & malformed streams.
pub fn generate_codec_fuse_truncated_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w14_f6_codec_fuse_{idx:02}");
        let source = match idx % 4 {
            0 => build_two_stage_hex_varint_truncated(rng),
            1 => build_three_stage_hex_rle_checksum(rng),
            2 => build_empty_and_one_byte_stream_pipeline(rng),
            _ => build_adversarial_mid_varint_malformed_pipeline(rng),
        };
        out.push(FuzzProgram {
            tag,
            family: "fam6_codec_fuse_truncated",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_nested_gamma_theta_sroa(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(6, 14);
    let k = rng.range_i64(2, 7);
    format!(
        r#"type Inner = {{ lo: int, hi: int }};
type Outer = {{ span: Inner, weight: int }};

main() -> int {{
  res = loop i {{
    initial .st: Outer = {{ .span = {{ .lo = 0; .hi = 1; }}; .weight = 1; }};
    while i < {n};
    st' = if (i mod 3) == 0 {{
      st with {{ span = st.span with {{ lo = st.span.lo + i }}, weight = st.weight + {k} }}
    }} else if (i mod 3) == 1 {{
      st with {{ span = st.span with {{ hi = st.span.hi + i * 2 }} }}
    }} else {{
      st with {{ weight = st.weight * 2 - 1 }}
    }};
  }};
  res.st.span.lo * 100 + res.st.span.hi * 10 + res.st.weight
}}
"#
    )
}

fn build_interproc_multilevel_sroa(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(5, 12);
    let step = rng.range_i64(2, 9);
    format!(
        r#"type Vec2 = {{ x: int, y: int }};
type Body = {{ pos: Vec2, vel: Vec2 }};

local advance(b: Body, k: int) -> Body {{
  np = {{ .x = b.pos.x + b.vel.x; .y = b.pos.y + b.vel.y; }};
  nv = if (k mod 2) == 0 {{
    {{ .x = b.vel.x + 1; .y = b.vel.y; }}
  }} else {{
    {{ .x = b.vel.x; .y = b.vel.y + {step}; }}
  }};
  {{ .pos = np; .vel = nv; }}
}}

main() -> int {{
  out = loop i {{
    initial .b: Body = {{ .pos = {{ .x = 1; .y = 2; }}; .vel = {{ .x = 1; .y = 1; }}; }};
    while i < {n};
    b' = advance(b, i);
  }};
  out.b.pos.x * 31 + out.b.pos.y * 17 + out.b.vel.x + out.b.vel.y
}}
"#
    )
}

fn build_escaping_vs_nonescaping_sroa(rng: &mut SeedRng) -> String {
    let n = rng.range_usize(4, 9);
    let bias = rng.range_i64(1, 12);
    format!(
        r#"type Node = {{ id: int, val: int }};

main() -> int {{
  res = loop i {{
    initial .cur: Node = {{ .id = 0; .val = {bias}; }};
    initial .snap: [Node] = [];
    while i < {n};
    nxt = {{ .id = cur.id + 1; .val = cur.val + i * 3; }};
    snap' = if (i mod 2) == 0 then snap.push(nxt) else snap;
    cur' = nxt;
  }};
  first = res.snap[0] else #outOfBounds -> {{ .id = 0; .val = 0; }};
  res.cur.id * 1000 + res.cur.val + res.snap.len * 10 + first.val
}}
"#
    )
}

fn build_two_level_nested_loop_record_sroa(rng: &mut SeedRng) -> String {
    let outer_n = rng.range_usize(4, 8);
    let inner_n = rng.range_usize(3, 6);
    format!(
        r#"main() -> int {{
  outer = loop i {{
    initial .acc: int = 0;
    initial .cnt: int = 0;
    while i < {outer_n};
    inner = loop j {{
      initial .s: int = i;
      initial .t: int = 1;
      while j < {inner_n};
      s' = if ((i + j) mod 2) == 0 then (s + j) else (s + 2);
      t' = t + 1;
    }};
    acc' = acc + inner.s;
    cnt' = cnt + inner.t;
  }};
  outer.acc * 13 + outer.cnt
}}
"#
    )
}

const HEX_HELPERS: &str = r#"
local hex_nib(b: int) -> int | #badEncoding =
  if b >= 48 && b <= 57 then b - 48
  else if b >= 65 && b <= 70 then b - 55
  else if b >= 97 && b <= 102 then b - 87
  else #badEncoding;

local decode_hex(raw: [int]) -> [int] | #badEncoding =
  if raw.len mod 2 != 0 {
    #badEncoding
  } else {
    pairs = raw.len div 2;
    res = loop i {
      initial .out: [int] = [];
      initial .bad = false;
      while i < pairs && !bad;
      hi = hex_nib(raw[i * 2] else #outOfBounds -> -1) else #badEncoding -> -1;
      lo = hex_nib(raw[i * 2 + 1] else #outOfBounds -> -1) else #badEncoding -> -1;
      if hi < 0 || lo < 0 { bad' = true; } else { out' = out.push(hi * 16 + lo); };
    };
    if res.bad then #badEncoding else res.out
  };
"#;

const VARINT_HELPERS: &str = r#"
local decode_varints(bs: [int]) -> [int] | #truncated = {
  res = loop {
    initial pos = 0;
    initial .vals: [int] = [];
    initial .cur = 0;
    initial .shift: int[0..] = 0;
    initial .in_num = false;
    while pos < bs.len;
    b = bs[pos] else #outOfBounds -> 0;
    low = bitAnd(b, 127);
    next_cur = cur + shl(low, shift);
    if bitAnd(b, 128) == 0 {
      vals' = vals.push(next_cur);
      cur' = 0;
      shift' = 0;
      in_num' = false;
    } else {
      cur' = next_cur;
      shift' = shift + 7;
      in_num' = true;
    };
    pos' = pos + 1;
  };
  if res.in_num then #truncated else res.vals
};
"#;

fn build_two_stage_hex_varint_truncated(rng: &mut SeedRng) -> String {
    let v_byte = rng.range_i64(48, 57);
    format!(
        r#"{HEX_HELPERS}{VARINT_HELPERS}
local run_pipe(raw: [int]) -> int =
  match decode_hex(raw) {{
    #badEncoding -> -100,
    bs -> match decode_varints(bs) {{
      #truncated -> -200,
      vs -> vs.len * 10 + (vs[0] else #outOfBounds -> 0),
    }},
  }};

main() -> int {{
  ok = run_pipe([56, 48, 48, 49]);
  trunc = run_pipe([56, 48]);
  odd = run_pipe([{v_byte}]);
  empty = run_pipe([]);
  ok * 1000 + trunc + odd + empty
}}
"#
    )
}

fn build_three_stage_hex_rle_checksum(rng: &mut SeedRng) -> String {
    let val_hi = *rng.pick(&[51_i64, 52, 53]);
    format!(
        r#"{HEX_HELPERS}
local expand_rle(bs: [int]) -> [int] | #truncated =
  if bs.len mod 2 != 0 {{
    #truncated
  }} else {{
    pairs = bs.len div 2;
    loop i {{
      initial .out: [int] = [];
      while i < pairs;
      cnt = bitAnd(bs[i * 2] else #outOfBounds -> 0, 7);
      val = bs[i * 2 + 1] else #outOfBounds -> 0;
      out' = loop j {{
        initial .acc = out;
        while j < cnt;
        acc' = acc.push(val);
      }}.acc;
    }}.out
  }};

local pipe3(raw: [int]) -> int =
  match decode_hex(raw) {{
    #badEncoding -> -11,
    s1 -> match expand_rle(s1) {{
      #truncated -> -22,
      s2 -> loop i {{
        initial .sum = s2.len;
        while i < s2.len;
        sum' = sum + (s2[i] else #outOfBounds -> 0);
      }}.sum,
    }},
  }};

main() -> int {{
  a = pipe3([48, 50, {val_hi}, 49]);
  b = pipe3([48, 50]);
  c = pipe3([90, 90]);
  a * 100 + b + c
}}
"#
    )
}

fn build_empty_and_one_byte_stream_pipeline(rng: &mut SeedRng) -> String {
    let b0 = rng.range_i64(1, 120);
    format!(
        r#"{HEX_HELPERS}{VARINT_HELPERS}
main() -> int {{
  e0 = match decode_varints([]) {{ #truncated -> -1, vs -> vs.len }};
  e1 = match decode_varints([{b0}]) {{ #truncated -> -2, vs -> vs[0] else #outOfBounds -> 0 }};
  e2 = match decode_varints([128 + {b0}]) {{ #truncated -> -3, vs -> vs.len }};
  h0 = match decode_hex([]) {{ #badEncoding -> -4, bs -> bs.len }};
  h1 = match decode_hex([48]) {{ #badEncoding -> -5, bs -> bs.len }};
  e0 * 1000 + e1 * 10 + e2 + h0 + h1
}}
"#
    )
}

fn build_adversarial_mid_varint_malformed_pipeline(rng: &mut SeedRng) -> String {
    let mid = fmt_int_arr(&[129, 130, rng.range_i64(1, 63), 131]);
    let good = fmt_int_arr(&[129, 130, rng.range_i64(1, 63)]);
    format!(
        r#"{HEX_HELPERS}{VARINT_HELPERS}
main() -> int {{
  r_good = match decode_varints({good}) {{ #truncated -> -7, vs -> vs[0] else #outOfBounds -> 0 }};
  r_mid = match decode_varints({mid}) {{ #truncated -> -9, vs -> vs.len }};
  r_bad_hex = match decode_hex([48, 122]) {{ #badEncoding -> -13, bs -> bs.len }};
  r_good + r_mid * 10 + r_bad_hex
}}
"#
    )
}
