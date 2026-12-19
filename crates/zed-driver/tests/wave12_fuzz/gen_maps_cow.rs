//! Categories 1 & 2 (40 programs, `#142`):
//! - Cat 1 (20): `FlatMap`/`PMap` unique-owner (`RC=1`) vs aliased persistent (`RC>=2`) CoW
//!   interleaved insert/update/remove/lookup stress across promotion boundaries.
//! - Cat 2 (20): `PVec`/`PAM` radix-32 (`31/32/33/64/65`) & ordered `Set`/`Map` unique vs
//!   aliased persistent CoW interleaved mutation & lookup stress.

use super::prng::{FuzzProgram, SeedRng};

/// Category 1 (20 programs): `FlatMap`/`PMap` unique (`RC=1`) vs aliased persistent (`RC>=2`) CoW.
pub fn generate_flatmap_pmap_cow_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_flatmap_unique_overwrite_remove(rng, idx),
            1 => gen_flatmap_to_pmap_promotion_cow(rng, idx),
            2 => gen_pmap_multi_snapshot_interleave(rng, idx),
            3 => gen_pmap_string_keys_unique_vs_shared(rng, idx),
            _ => gen_map_delete_reinsert_balance_stress(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c1_map_cow_{idx:02}"),
            category: "cat1_flatmap_pmap_rc1_vs_cow",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_flatmap_unique_overwrite_remove(rng: &mut SeedRng, idx: usize) -> String {
    let n = [4, 8, 12, 16][idx % 4];
    let stride = rng.range_i64(3, 11);
    format!(
        r#"main() -> int {{
  m = loop i {{
    initial .acc: Map(int, int) = Map();
    while i < {n};
    acc' = acc.set(i * {stride}, i * 5 + {idx});
  }}.acc;
  m2 = loop i {{
    initial .acc = m;
    while i < {n};
    k = i * {stride};
    acc' = if (i mod 3) == 0 then acc.remove(k) else acc.set(k, i * 11 + 1);
  }}.acc;
  sum = loop i {{
    initial .s = 0;
    while i < {n};
    s' = s + (m2[i * {stride}] else #notFound -> 0);
  }}.s;
  sum + m2.len
}}
"#
    )
}

fn gen_flatmap_to_pmap_promotion_cow(rng: &mut SeedRng, idx: usize) -> String {
    let pre = [12, 15, 16, 17][idx % 4];
    let post = rng.range_usize(18, 44);
    format!(
        r#"main() -> int {{
  snap_flat = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {pre};
    m' = m.set(i, i * 7 + 1);
  }}.m;
  promoted = loop i {{
    initial .m = snap_flat;
    while i < {post};
    m' = m.set(i + {pre}, i * 13 + {idx});
  }}.m;
  cow_branch = promoted.set(0, 9999).remove({pre} - 1);
  s0 = snap_flat[0] else #notFound -> -1;
  p0 = promoted[0] else #notFound -> -1;
  c0 = cow_branch[0] else #notFound -> -1;
  s_last = snap_flat[{pre} - 1] else #notFound -> -1;
  c_last = cow_branch[{pre} - 1] else #notFound -> 0;
  s0 + p0 + c0 + s_last + c_last + snap_flat.len + promoted.len + cow_branch.len
}}
"#
    )
}

fn gen_pmap_multi_snapshot_interleave(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(24, 52);
    let bump = rng.range_i64(2, 9);
    format!(
        r#"main() -> int {{
  base = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i, i + {bump});
  }}.m;
  s1 = base.set(5, 500).set(10, 1000);
  s2 = s1.remove(5).set(15, 1500 + {idx});
  s3 = loop i {{
    initial .m = s2;
    while i < 12;
    m' = m.set(i * 2, i * 100);
  }}.m;
  a = (base[5] else #notFound -> -1) + (s1[5] else #notFound -> -1);
  b = (s2[5] else #notFound -> 0) + (s2[15] else #notFound -> -1);
  c = (s3[4] else #notFound -> -1) + base.len + s1.len + s2.len + s3.len;
  a + b + c
}}
"#
    )
}

fn gen_pmap_string_keys_unique_vs_shared(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(3, 7);
    let w = rng.ascii_word(len);
    format!(
        r#"main() -> int {{
  m0 = Map(("{w}_0", 10), ("{w}_1", 20), ("{w}_2", 30), ("{w}_3", 40));
  snap = m0.set("{w}_4", 50);
  m_u = snap.set("{w}_1", 200).remove("{w}_2").set("{w}_5", 60 + {idx});
  a = (snap["{w}_1"] else #notFound -> 0) + (snap["{w}_2"] else #notFound -> 0);
  b = (m_u["{w}_1"] else #notFound -> 0) + (m_u["{w}_2"] else #notFound -> 0) + (m_u["{w}_5"] else #notFound -> 0);
  a + b + snap.len + m_u.len
}}
"#
    )
}

fn gen_map_delete_reinsert_balance_stress(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(32, 64);
    let step = rng.range_i64(5, 17);
    format!(
        r#"main() -> int {{
  m1 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set((i * {step}) mod ({n} + 11), i + 1);
  }}.m;
  m2 = loop i {{
    initial .m = m1;
    while i < {n} div 2;
    m' = m.remove((i * {step}) mod ({n} + 11));
  }}.m;
  m3 = loop i {{
    initial .m = m2;
    while i < {n} div 2;
    m' = m.set((i * {step}) mod ({n} + 11), i * 3 + {idx});
  }}.m;
  m1.len + m2.len + m3.len + (m3[0] else #notFound -> 0)
}}
"#
    )
}

/// Category 2 (20 programs): `PVec`/`PAM` radix-32 & ordered `Set`/`Map` unique vs aliased CoW.
pub fn generate_pvec_pam_cow_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_pvec_radix32_push_set_unique(rng, idx),
            1 => gen_pvec_radix32_snapshot_cow(rng, idx),
            2 => gen_pvec_multi_branch_aliasing(rng, idx),
            3 => gen_pam_map_diff_rekey_cow(rng, idx),
            _ => gen_pam_set_where_group_cow(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c2_pvec_pam_{idx:02}"),
            category: "cat2_pvec_pam_rc1_vs_cow",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_pvec_radix32_push_set_unique(rng: &mut SeedRng, idx: usize) -> String {
    let n = [31, 32, 33, 64, 65, 96][idx % 6];
    let mul = rng.range_i64(2, 7);
    format!(
        r#"main() -> int {{
  xs = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i * {mul} + 1);
  }}.v;
  ys = loop i {{
    initial .v = xs;
    while i < {n};
    cur = v[i] else #outOfBounds -> 0;
    v' = v.set(i, cur + (i mod 5) + {idx}) else #outOfBounds -> v;
  }}.v;
  ys.sum + ys.len
}}
"#
    )
}

fn gen_pvec_radix32_snapshot_cow(rng: &mut SeedRng, idx: usize) -> String {
    let n = [31, 32, 33, 64, 65][idx % 5];
    let add = rng.range_usize(4, 16);
    format!(
        r#"main() -> int {{
  snap = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i + 10);
  }}.v;
  grown = loop i {{
    initial .v = snap;
    while i < {add};
    v' = v.push(1000 + i + {idx});
  }}.v;
  patched = snap.set(0, 777) else #outOfBounds -> snap;
  patched2 = patched.set({n} - 1, 888) else #outOfBounds -> patched;
  (snap[0] else #outOfBounds -> -1)
    + (snap[{n} - 1] else #outOfBounds -> -1)
    + (patched2[0] else #outOfBounds -> -1)
    + (patched2[{n} - 1] else #outOfBounds -> -1)
    + (grown[grown.len - 1] else #outOfBounds -> -1)
    + snap.len
    + grown.len
}}
"#
    )
}

fn gen_pvec_multi_branch_aliasing(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(34, 70);
    format!(
        r#"main() -> int {{
  root = loop i {{
    initial .v: [int] = [];
    while i < {n};
    v' = v.push(i * 2);
  }}.v;
  b1 = root.set(1, 111) else #outOfBounds -> root;
  b2 = root.set(32, 322) else #outOfBounds -> root;
  b3 = b1.push(999 + {idx});
  (root[1] else #outOfBounds -> 0)
    + (root[32] else #outOfBounds -> 0)
    + (b1[1] else #outOfBounds -> 0)
    + (b2[32] else #outOfBounds -> 0)
    + (b3[b3.len - 1] else #outOfBounds -> 0)
}}
"#
    )
}

fn gen_pam_map_diff_rekey_cow(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(14, 34);
    let off = rng.range_i64(2, 6);
    format!(
        r#"main() -> int {{
  m1 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i, i * 3 + {idx});
  }}.m;
  m2 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {n};
    m' = m.set(i + {off}, i * 3 + {idx});
  }}.m;
  d = m1.diff(m2);
  kept = m1.where(v -> (v mod 2) == 0);
  re = kept.reindex(k -> k + 50);
  d.len + kept.len + re.len + m1.len + m2.len
}}
"#
    )
}

fn gen_pam_set_where_group_cow(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(1, 15);
    let b = a + 7;
    let c = b + 11;
    let d = c + 13;
    format!(
        r#"main() -> int {{
  s = Set({a}, {b}, {c}, {d}, {a} + 2, {b} + 2);
  ev = s.where(x -> (x mod 2) == 0);
  g = s.group(x -> x mod 3);
  g0 = g[0] else #notFound -> Map();
  s.len + ev.len + g.len + g0.len + {idx}
}}
"#
    )
}
