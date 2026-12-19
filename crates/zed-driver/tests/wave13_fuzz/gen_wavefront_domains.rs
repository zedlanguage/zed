//! Categories 7 & 8 (40 programs): 2D wavefront tiled DP & Levenshtein anti-diagonal
//! recurrences + real `zed/selfhost/domains` (`FiniteSet`, `Interval`, `Congruence`)
//! solver probes verified under 4-way differential parity.

use std::error::Error;

use super::harness::load_selfhost_bundle;
use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 7 (20 programs): 2D wavefront tiled DP (Levenshtein recursive-to-DP,
/// LCS 2D recurrence, weighted edit distance, and grid-path anti-diagonal recurrences).
pub fn generate_wavefront_dp_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c7_wavefront_dp_{idx:02}");
        let source = match idx % 4 {
            0 => build_levenshtein_rec_dp(rng),
            1 => build_lcs_2d_recurrence(rng),
            2 => build_weighted_edit_2d_recurrence(rng),
            _ => build_grid_min_cost_2d_recurrence(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat7_wavefront_2d_dp_levenshtein",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 8 (20 programs): Pure-Zed `zed/selfhost/domains` solver probes covering
/// `FiniteSet`, `Interval`, and `Congruence` abstract domain laws.
pub fn generate_selfhost_domains_programs(
    rng: &mut SeedRng,
) -> Result<Vec<FuzzProgram>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c8_selfhost_domains_{idx:02}");
        let source = match idx % 3 {
            0 => build_finite_set_domain_probe(rng)?,
            1 => build_interval_domain_probe(rng)?,
            _ => build_congruence_domain_probe(rng)?,
        };
        out.push(FuzzProgram {
            tag,
            category: "cat8_selfhost_domains_solvers",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    Ok(out)
}

fn build_levenshtein_rec_dp(rng: &mut SeedRng) -> String {
    let m = rng.range_usize(4, 9);
    let n = rng.range_usize(4, 9);
    let a = fmt_int_arr(&rng.int_vec(m, 0, 4));
    let b = fmt_int_arr(&rng.int_vec(n, 0, 4));
    format!(
        r#"lev_rec(a: [int], b: [int], i: int[0..], j: int[0..]) -> int =
  if i == 0 {{ j }}
  else if j == 0 {{ i }}
  else {{
    ai = a[i - 1] else #outOfBounds -> 0;
    bj = b[j - 1] else #outOfBounds -> 0;
    cost = if ai == bj then 0 else 1;
    d_up = lev_rec(a, b, i - 1, j) + 1;
    d_left = lev_rec(a, b, i, j - 1) + 1;
    d_diag = lev_rec(a, b, i - 1, j - 1) + cost;
    min(min(d_up, d_left), d_diag)
  }};

main() -> int {{
  a = {a};
  b = {b};
  lev_rec(a, b, a.len, b.len)
}}
"#
    )
}

fn build_lcs_2d_recurrence(rng: &mut SeedRng) -> String {
    let m = rng.range_usize(5, 10);
    let n = rng.range_usize(5, 10);
    let a = fmt_int_arr(&rng.int_vec(m, 0, 3));
    let b = fmt_int_arr(&rng.int_vec(n, 0, 3));
    format!(
        r#"lcs_len(a: [int], b: [int], m: int[0..], n: int[0..]) -> int {{
  d[i in 1..=m][j in 1..=n] =
    if (a[i - 1] else #outOfBounds -> -1) == (b[j - 1] else #outOfBounds -> -2)
    then d[i - 1][j - 1] + 1
    else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0, d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}}

main() -> int {{
  a = {a};
  b = {b};
  lcs_len(a, b, a.len, b.len)
}}
"#
    )
}

fn build_weighted_edit_2d_recurrence(rng: &mut SeedRng) -> String {
    let m = rng.range_usize(4, 9);
    let n = rng.range_usize(4, 9);
    let ins_w = rng.range_i64(1, 3);
    let del_w = rng.range_i64(1, 3);
    let sub_w = rng.range_i64(2, 4);
    let a = fmt_int_arr(&rng.int_vec(m, 0, 4));
    let b = fmt_int_arr(&rng.int_vec(n, 0, 4));
    format!(
        r#"wedit(a: [int], b: [int], m: int[0..], n: int[0..]) -> int {{
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + {del_w}, d[i][j - 1] + {ins_w}),
    d[i - 1][j - 1] + (if (a[i - 1] else #outOfBounds -> -1) == (b[j - 1] else #outOfBounds -> -2) then 0 else {sub_w})
  ) with d[0][j in 0..=n] = j * {ins_w}, d[i in 1..=m][0] = i * {del_w};
  d[m][n] else #notFound -> 0
}}

main() -> int {{
  a = {a};
  b = {b};
  wedit(a, b, a.len, b.len)
}}
"#
    )
}

fn build_grid_min_cost_2d_recurrence(rng: &mut SeedRng) -> String {
    let m = rng.range_usize(4, 8);
    let n = rng.range_usize(4, 8);
    let row_w = fmt_int_arr(&rng.int_vec(m, 1, 7));
    let col_w = fmt_int_arr(&rng.int_vec(n, 1, 7));
    format!(
        r#"grid_dp(rw: [int], cw: [int], m: int[0..], n: int[0..]) -> int {{
  d[i in 1..=m][j in 1..=n] =
    min(min(d[i - 1][j], d[i][j - 1]), d[i - 1][j - 1])
    + (rw[i - 1] else #outOfBounds -> 1)
    + (cw[j - 1] else #outOfBounds -> 1)
    with d[0][j in 0..=n] = j * 3, d[i in 1..=m][0] = i * 3;
  d[m][n] else #notFound -> 0
}}

main() -> int {{
  rw = {row_w};
  cw = {col_w};
  grid_dp(rw, cw, rw.len, cw.len)
}}
"#
    )
}

fn build_finite_set_domain_probe(rng: &mut SeedRng) -> Result<String, Box<dyn Error>> {
    let _rlen = rng.range_usize(3, 6);
    let a = fmt_int_arr(&rng.int_vec(_rlen, -8, 12));
    let _rlen = rng.range_usize(3, 6);
    let b = fmt_int_arr(&rng.int_vec(_rlen, -8, 12));
    let drop_v = rng.range_i64(-8, 12);
    let driver = format!(
        r#"main() -> int {{
  sa = fs_from_vec({a});
  sb = fs_from_vec({b});
  su = fs_union(sa, sb);
  si = fs_intersect(sa, sb);
  sd = fs_diff(sa, sb);
  sw = fs_without(su, {drop_v});
  sub_ok = if fs_is_subset_of(si, sa) && fs_is_subset_of(sa, su) then 1 else 0;
  sub_ok * 1000 + fs_len(su) * 100 + fs_len(si) * 10 + fs_len(sd) + fs_len(sw)
}}
"#
    );
    load_selfhost_bundle(&["domains/core_ds.zed", "domains/finite_set.zed"], &driver)
}

fn build_interval_domain_probe(rng: &mut SeedRng) -> Result<String, Box<dyn Error>> {
    let a_lo = rng.range_i64(-20, 10);
    let a_hi = a_lo + rng.range_i64(0, 15);
    let b_lo = rng.range_i64(-15, 15);
    let b_hi = b_lo + rng.range_i64(0, 15);
    let probe = rng.range_i64(-15, 25);
    let driver = format!(
        r#"main() -> int {{
  a = iv_closed(#finite(v: {a_lo}), #finite(v: {a_hi}));
  b = iv_closed(#finite(v: {b_lo}), #finite(v: {b_hi}));
  j = iv_join(a, b);
  m = iv_meet(a, b);
  s = iv_add(a, b);
  d = iv_sub(a, b);
  ab = iv_abs(d);
  w = iv_widen_with(a, j, [0, 10, 20]);
  ok_sub = if iv_is_subset_of(a, j) && iv_is_subset_of(b, j) && iv_is_subset_of(j, w) then 1 else 0;
  ok_mem = if iv_contains(j, {probe}) then 1 else 0;
  ok_emp = if iv_is_empty(m) then 0 else 1;
  sw = match iv_width(s) {{ #none -> 0, n -> n }};
  abw = match iv_width(ab) {{ #none -> 0, n -> n }};
  ok_sub * 10000 + ok_mem * 1000 + ok_emp * 100 + sw + abw
}}
"#
    );
    load_selfhost_bundle(
        &[
            "domains/core_num.zed",
            "domains/core_ds.zed",
            "domains/bound.zed",
            "domains/interval_ops.zed",
            "domains/interval.zed",
        ],
        &driver,
    )
}

fn build_congruence_domain_probe(rng: &mut SeedRng) -> Result<String, Box<dyn Error>> {
    let m1 = rng.range_i64(2, 9);
    let r1 = rng.range_i64(0, m1 - 1);
    let m2 = rng.range_i64(2, 9);
    let r2 = rng.range_i64(0, m2 - 1);
    let scale = rng.range_i64(2, 5);
    let probe = rng.range_i64(-12, 24);
    let driver = format!(
        r#"main() -> int {{
  c1 = cong_new({m1}, {r1});
  c2 = cong_new({m2}, {r2});
  cj = cong_join(c1, c2);
  cs = cong_add(c1, c2);
  cd = cong_sub(c1, c2);
  ck = cong_scale(c1, {scale});
  cm = cong_mul(c1, c2);
  ok_sub = if cong_is_subset_of(c1, cj) && cong_is_subset_of(c2, cj) then 1 else 0;
  ok_p1 = if cong_contains(cj, {probe}) then 1 else 0;
  ok_p2 = if cong_contains(cs, {r1} + {r2}) then 1 else 0;
  ok_p3 = if cong_contains(ck, {r1} * {scale}) then 1 else 0;
  ok_p4 = if cong_contains(cm, {r1} * {r2}) then 1 else 0;
  ok_p5 = if cong_contains(cd, {r1} - {r2}) then 1 else 0;
  ok_sub * 100000 + ok_p1 * 10000 + ok_p2 * 1000 + ok_p3 * 100 + ok_p4 * 10 + ok_p5
}}
"#
    );
    load_selfhost_bundle(
        &[
            "domains/core_num.zed",
            "domains/refusal.zed",
            "domains/congruence.zed",
        ],
        &driver,
    )
}
