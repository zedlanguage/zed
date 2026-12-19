//! Categories 7 & 8 (40 programs):
//! - Cat 7 (20): `FlatMap`/`PMap`/`PVec`/`PAM` unique-owner fast paths vs shared-owner CoW aliasing.
//! - Cat 8 (20): Composed adversarial cross-feature pipelines combining 3+ Wave 11 optimizations.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit};

/// Category 7 (20 programs): `FlatMap`/`PMap`/`PVec`/`PAM` unique vs shared CoW paths.
pub fn generate_maps_pvec_pam_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_flatmap_to_pmap_unique_program(rng, idx),
            1 => gen_map_shared_cow_aliasing_program(rng, idx),
            2 => gen_pvec_radix32_unique_program(rng, idx),
            3 => gen_pvec_shared_cow_aliasing_program(rng, idx),
            _ => gen_pam_set_map_diff_rekey_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c7_maps_pvec_{idx:02}"),
            category: "cat7_maps_pvec_pam_unique_shared",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_flatmap_to_pmap_unique_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [8, 16, 24, 40, 64][idx % 5];
    let step = rng.range_i64(3, 13);
    format!(
        r#"main() -> int {{
  m = loop i {{
    initial .acc: Map(int, int) = Map();
    while i < {n};
    k = (i * {step}) mod ({n} + 7);
    acc' = acc.set(k, i * 10 + {idx});
  }}.acc;
  m2 = loop i {{
    initial .acc = m;
    while i < {n} div 2;
    k = (i * {step}) mod ({n} + 7);
    acc' = acc.remove(k);
  }}.acc;
  sum = loop i {{
    initial .s = 0;
    while i < {n} + 7;
    s' = s + (m2[i] else #notFound -> 0);
  }}.s;
  sum + m2.len
}}
"#
    )
}

fn gen_map_shared_cow_aliasing_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [6, 12, 20, 36][idx % 4];
    let delta = rng.range_i64(5, 19);
    format!(
        r#"main() -> int {{
  snap = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i, i * 3 + 1);
  }}.m;
  mut1 = loop i {{
    initial .m = snap;
    while i < {n};
    m' = if (i mod 2) == 0 then m.set(i, i * 3 + {delta}) else m.remove(i);
  }}.m;
  mut2 = snap.set(0, 999).set({n} + 1, {idx});
  s_snap = loop i {{ initial .s = 0; while i < {n}; s' = s + (snap[i] else #notFound -> -1); }}.s;
  s_mut1 = loop i {{ initial .s = 0; while i < {n}; s' = s + (mut1[i] else #notFound -> 0); }}.s;
  s_snap + s_mut1 + (mut2[0] else #notFound -> 0) + snap.len + mut1.len + mut2.len
}}
"#
    )
}

fn gen_pvec_radix32_unique_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [31, 32, 33, 64, 65][idx % 5];
    let mult = rng.range_i64(2, 9);
    format!(
        r#"main() -> int {{
  xs = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i * {mult} + 1);
  }}.v;
  ys = loop i {{
    initial .v = xs;
    while i < {n};
    cur = v[i] else #outOfBounds -> 0;
    v' = v.set(i, cur + {idx}) else #outOfBounds -> v;
  }}.v;
  sum = loop i {{
    initial .s = 0;
    while i < ys.len;
    s' = s + (ys[i] else #outOfBounds -> 0);
  }}.s;
  sum + ys.len
}}
"#
    )
}

fn gen_pvec_shared_cow_aliasing_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [16, 32, 35, 68][idx % 4];
    let extra = rng.range_usize(3, 12);
    format!(
        r#"main() -> int {{
  snap = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i + 10);
  }}.v;
  branch_a = loop i {{
    initial .v = snap;
    while i < {extra};
    v' = v.push(i * 100 + {idx});
  }}.v;
  branch_b = snap.set(0, 777) else #outOfBounds -> snap;
  a0 = snap[0] else #outOfBounds -> -1;
  b0 = branch_b[0] else #outOfBounds -> -1;
  alast = branch_a[branch_a.len - 1] else #outOfBounds -> -1;
  a0 + b0 + alast + snap.len + branch_a.len + branch_b.len
}}
"#
    )
}

fn gen_pam_set_map_diff_rekey_program(rng: &mut SeedRng, idx: usize) -> String {
    let n = [10, 18, 28, 40][idx % 4];
    let shift = rng.range_i64(1, 5);
    format!(
        r#"main() -> int {{
  m1 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i, i * 2 + {idx});
  }}.m;
  m2 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i + {shift}, i * 2 + {idx});
  }}.m;
  d = m1.diff(m2);
  kept = m1.where(v -> (v mod 2) == 0);
  re = kept.reindex(k -> k + 100);
  d.len + kept.len + re.len + (re[100] else #notFound -> 0)
}}
"#
    )
}

/// Category 8 (20 programs): Composed adversarial cross-feature pipelines.
pub fn generate_composed_adversarial_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_composed_theta_maps_bimap_str(rng, idx),
            1 => gen_composed_licm_swar_cryptosafe(rng, idx),
            2 => gen_composed_cow_pvec_split_join_archive(rng, idx),
            _ => gen_composed_nested_trap_bimap_rope(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w11_c8_composed_{idx:02}"),
            category: "cat8_composed_adversarial",
            source,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_composed_theta_maps_bimap_str(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(10, 24);
    let _rlen = rng.range_usize(3, 8);
    let w = rng.ascii_word(_rlen);
    format!(
        r#"local TAG = {{ #a <-> 1, #b <-> 2, #c <-> 3 }};
type Acc = {{ pair: (int, int), m: Map(int, int) }};

main() -> (int, Utf8String) {{
  fin = loop i {{
    initial .st: Acc = {{ .pair = (0, 1); .m = Map(); }};
    while i < {n};
    (a, b) = st.pair;
    k = TAG.inv[(i mod 3) + 1] else #notFound -> #a;
    v = TAG[k] + a + b;
    st' = {{ .pair = (b, (a + b) mod 997); .m = st.m.set(i, v); }};
  }}.st;
  parts = loop i {{
    initial .ps: [Utf8String] = [];
    while i < 8;
    ps' = ps.push("{w}");
  }}.ps;
  joined = parts.concat("::").split("::").concat("-");
  (fin.m.len + (fin.m[0] else #notFound -> 0) + {idx}, joined)
}}
"#
    )
}

fn gen_composed_licm_swar_cryptosafe(rng: &mut SeedRng, idx: usize) -> String {
    let n = [4, 5, 6][idx % 3];
    let _rlen = rng.range_usize(14, 28);
    let bytes = fmt_bytes_lit(&rng.bytes_vec(_rlen));
    let _rlen = rng.range_usize(12, 22);
    let word = rng.ascii_word(_rlen);
    format!(
        r#"@cryptosafe
cs_mix(bs: Bytes, s: Utf8String) -> int = loop i {{
  initial .acc = 0;
  while i < bs.len;
  b = bs[i] else #outOfBounds -> 0;
  c = s.byte_at(i) else #outOfBounds -> 0;
  acc' = (acc + b + c) mod 1000003;
}}.acc;

row_dot(a: [f64], b: [f64], n: int) -> f64 = loop i {{
  initial .s = 0.0;
  while i < n;
  r = loop j {{
    initial .rs = 0.0;
    while j < n;
    va = a[i * n + j] else #outOfBounds -> 0.0;
    vb = b[i * n + j] else #outOfBounds -> 0.0;
    rs' = rs + va * vb;
  }}.rs;
  s' = s + r;
}}.s;

main() -> (int, f64, Any) {{
  a = loop i {{ initial .xs: [f64] = []; while i < {n} * {n}; xs' = xs.push(1.25); }}.xs;
  b = loop i {{ initial .xs: [f64] = []; while i < {n} * {n}; xs' = xs.push(0.5); }}.xs;
  csv_c = csv(#rfc4180);
  rt = csv_c.decode(csv_c.encode([["{word}", "k,{idx}"]]));
  (cs_mix({bytes}, "{word}"), row_dot(a, b, {n}), rt)
}}
"#
    )
}

fn gen_composed_cow_pvec_split_join_archive(rng: &mut SeedRng, idx: usize) -> String {
    let _rlen = rng.range_usize(10, 30);
    let payload = fmt_bytes_lit(&rng.bytes_vec(_rlen));
    let _rlen = rng.range_usize(4, 10);
    let w = rng.ascii_word(_rlen);
    format!(
        r#"main() -> (int, int, Any) {{
  snap = loop i {{ initial .v: [int] = []; while i < 36; v' = v.push(i + 1); }}.v;
  mut_v = snap.set(10, 999) else #outOfBounds -> snap;
  s = "{w}&&&{w}&&&{w}".split("&&&").concat("&&");
  gz = gzip().then(tar());
  arch = gz.decode(gz.encode([("p/item_{idx}.bin", 0, {payload})]));
  ((snap[10] else #outOfBounds -> 0) + (mut_v[10] else #outOfBounds -> 0), s.byte_len, arch)
}}
"#
    )
}

fn gen_composed_nested_trap_bimap_rope(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(6, 14);
    let _rlen = rng.range_usize(7, 15);
    let w1 = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(7, 15);
    let w2 = rng.ascii_word(_rlen);
    format!(
        r#"local OP = {{ #add <-> 10, #mul <-> 20 }};

main() -> int {{
  s = "{w1}" ++ "é" ++ "{w2}";
  res = loop i {{
    initial st: (int, int) = (0, OP[#add]);
    while i < {n};
    (acc, step) = st;
    q = (50 div (i - 3)) else #divByZero -> OP[#mul];
    b = s.byte_at(i) else #outOfBounds -> 0;
    tag = OP.inv[step] else #notFound -> #add;
    st' = (acc + q + b + OP[tag], step);
    st'
  }};
  (out, _) = res;
  out + s.split("é").concat("-").byte_len + {idx}
}}
"#
    )
}
