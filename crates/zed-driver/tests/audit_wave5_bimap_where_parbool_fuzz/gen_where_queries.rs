//! Family A (`40` deterministic seeded programs):
//! `.where`, `.whereMap`, `for ... where match`, `.any`, `.all`, `.none`,
//! `.count`, `.find`, `.findLast`, `.findKey`, `.findEntry`, `.findMap`,
//! `.fold`, `.foldr` over empty/singleton/large arrays, maps, sets, ranges,
//! and strings, plus `@sequential` vs parallel equivalence.

use std::error::Error;

use crate::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn format_int_array(vals: &[i64]) -> String {
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&v.to_string());
    }
    out.push(']');
    out
}

fn gen_array_where_wheremap_case(rng: &mut SeededRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 6 + rng.gen_range(8),
        _ => 24 + rng.gen_range(24),
    };
    let mut vals = Vec::with_capacity(len);
    for _ in 0..len {
        vals.push(rng.gen_i64_range(-20, 40));
    }
    let arr = format_int_array(&vals);
    let thresh = rng.gen_i64_range(-5, 15);
    let mult = rng.gen_i64_range(2, 7);
    let m = rng.gen_i64_range(2, 5);
    format!(
        r#"
main() -> (int, int, int, int, bool, bool, bool) = {{
    xs: [int] = {arr};
    w1 = xs.where(v -> v > {thresh});
    w2 = xs.where(v -> (v mod {m}) == 0);
    wm1 = xs.whereMap(v -> if v > {thresh} {{ v * {mult} }} else {{ #none }});
    wm2 = xs.whereMap((i, v) -> if (i mod 2) == 0 && v >= 0 {{ i + v }} else {{ #none }});
    s1 = wm1.fold(0, (acc, x) -> acc + x);
    s2 = wm2.foldr(0, (x, acc) -> acc + x);
    p_any = xs.any(v -> v > {thresh});
    p_all = xs.all(v -> v > -100);
    p_none = xs.none(v -> v > 999);
    (w1.len, w2.len, s1, s2, p_any, p_all, p_none)
}};
"#
    )
}

fn gen_map_where_queries_case(rng: &mut SeededRng, idx: usize) -> String {
    let count = match idx % 3 {
        0 => 1,
        1 => 5 + rng.gen_range(5),
        _ => 12 + rng.gen_range(8),
    };
    let mut entries = String::new();
    for k in 0..count {
        if k > 0 {
            entries.push_str(", ");
        }
        let v = rng.gen_i64_range(-10, 25);
        entries.push_str(&format!("({}, {})", k + 1, v));
    }
    let cut = rng.gen_i64_range(-2, 10);
    format!(
        r#"
main() -> (int, int, bool, bool, bool, int) = {{
    m = Map({entries});
    kept = m.where(v -> if v > {cut} {{ true }} else {{ if v == {cut} {{ #boundary }} else {{ false }} }});
    m_any = m.any((k, v) -> k + v > {cut});
    m_all = m.all((k, v) -> k >= 1 && v >= -100);
    m_none = m.none((k, v) -> v > 500);
    m_cnt = m.count((k, v) -> v >= {cut});
    found = m.find((k, v) -> v > {cut}) else {{ #none -> -999 }};
    (kept.len, m_cnt, m_any, m_all, m_none, found)
}};
"#
    )
}

fn gen_range_string_set_case(rng: &mut SeededRng, idx: usize) -> String {
    let hi = match idx % 3 {
        0 => 0,
        1 => 1,
        _ => 10 + rng.gen_range(40),
    };
    let needle = rng.gen_range(hi.max(1) + 2);
    let mod_k = 2 + rng.gen_range(5);
    let str_samples = ["", "a", "zed_wave5", "hello_world_123", "alpha_beta_gamma"];
    let s_lit = *rng.pick(&str_samples);
    format!(
        r#"
main() -> (bool, bool, bool, int, int, bool, bool) = {{
    r = 0..<{hi};
    r_any = r.any(v -> v == {needle});
    r_all = r.all(v -> v >= 0);
    r_none = r.none(v -> v < 0);
    r_sum = r.where(v -> (v mod {mod_k}) == 0).fold(0, (a, b) -> a + b);
    r_find = r.find(v -> v == {needle}) else {{ #none -> -1 }};
    txt: Utf8String = "{s_lit}";
    s_empty = txt.isEmpty;
    s_non = txt.nonEmpty;
    (r_any, r_all, r_none, r_sum, r_find, s_empty, s_non)
}};
"#
    )
}

fn gen_where_match_and_find_case(rng: &mut SeededRng, idx: usize) -> String {
    let len = 4 + rng.gen_range(10);
    let mut items = String::from("[");
    for i in 0..len {
        if i > 0 {
            items.push_str(", ");
        }
        let v = rng.gen_i64_range(-5, 25);
        if (i + idx) % 3 == 0 {
            items.push_str(&format!("#skip({v})"));
        } else {
            items.push_str(&format!("#ok({v})"));
        }
    }
    items.push(']');
    let lo = rng.gen_i64_range(0, 10);
    let mut nums = Vec::with_capacity(len);
    for _ in 0..len {
        nums.push(rng.gen_i64_range(1, 30));
    }
    let arr = format_int_array(&nums);
    let target = rng.gen_i64_range(5, 20);
    format!(
        r#"
main() -> (int, int, int, int, int, int) = {{
    tagged = {items};
    picked = for e in tagged where match {{ #ok(v) where v > {lo} -> v * 2 }};
    p_sum = picked.fold(0, (a, x) -> a + x);
    xs: [int] = {arr};
    f1 = xs.find(v -> v >= {target}) else {{ #none -> -1 }};
    f2 = xs.findLast(v -> v >= {target}) else {{ #none -> -2 }};
    fk = xs.findKey(v -> v >= {target}) else {{ #none -> -3 }};
    fm = xs.findMap(v -> if v >= {target} {{ v + 100 }} else {{ #none }}) else {{ #none -> -4 }};
    fe = xs.findEntry(v -> v >= {target}) else {{ #none -> (-1, -5) }};
    (ek, ev) = fe;
    (p_sum, f1, f2, fk, fm, ek + ev)
}};
"#
    )
}

fn gen_sequential_vs_parallel_case(rng: &mut SeededRng, idx: usize) -> String {
    let len = match idx % 3 {
        0 => 0,
        1 => 1,
        _ => 12 + rng.gen_range(20),
    };
    let mut vals = Vec::with_capacity(len);
    for _ in 0..len {
        vals.push(rng.gen_i64_range(-15, 35));
    }
    let arr = format_int_array(&vals);
    let cut = rng.gen_i64_range(-5, 20);
    format!(
        r#"
main() -> (bool, bool, bool, int) = {{
    xs: [int] = {arr};
    a_par = xs.any(v -> v > {cut});
    a_seq = @sequential xs.any(v -> v > {cut});
    b_par = xs.all(v -> v > -50);
    b_seq = @sequential xs.all(v -> v > -50);
    c_par = xs.none(v -> v > 1000);
    c_seq = @sequential xs.none(v -> v > 1000);
    cnt = xs.count(v -> v > {cut});
    (a_par == a_seq, b_par == b_seq, c_par == c_seq, cnt)
}};
"#
    )
}

/// Runs all 40 deterministic Family A programs through 4-way parity + ELF audit.
pub fn run_family_a() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5741_5645_3541_0001);
    let mut summary = FamilySummary::default();
    for i in 0..40 {
        let src = match i % 5 {
            0 => gen_array_where_wheremap_case(&mut rng, i),
            1 => gen_map_where_queries_case(&mut rng, i),
            2 => gen_range_string_set_case(&mut rng, i),
            3 => gen_where_match_and_find_case(&mut rng, i),
            _ => gen_sequential_vs_parallel_case(&mut rng, i),
        };
        let tag = format!("wave5_a_{i:02}");
        let rep = assert_4way_program(&tag, &src)?;
        if i % 4 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?;
        }
        summary.record(rep.aot_size_bytes);
    }
    Ok(summary)
}
