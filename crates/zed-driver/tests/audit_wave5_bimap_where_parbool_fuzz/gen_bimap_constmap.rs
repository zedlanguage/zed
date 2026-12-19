//! Family C (`40` deterministic seeded programs + static negative controls):
//! First-class `BiMap` (`{ #a <-> 1, #b <-> 2 }`, `.inv`, `.inv.inv`, `.len`,
//! `.keys`, `.values`), total singleton-key constant maps (`{ #a -> 1 }`),
//! constant-map bijections with `.inverse` involution (`inv[m[k]] == k`),
//! `in` / `not in`, dynamic `Map.inverse else #collision`, and static `BiMap`
//! rejection of `E_DUP_BIMAP_KEY`, `E_DUP_BIMAP_VAL`, and removed `.collect`.

use std::error::Error;

use crate::prng::{
    FamilySummary, SeededRng, assert_4way_program, assert_compile_rejected,
    assert_elf_and_zero_leaks,
};

fn gen_first_class_bimap_case(rng: &mut SeededRng) -> String {
    let base = rng.gen_i64_range(1, 40) * 10;
    let v0 = base + 1;
    let v1 = base + 2;
    let v2 = base + 3;
    let v3 = base + 4;
    format!(
        r#"
main() -> (int, bool, int, int, int) = {{
    bm = {{ #k0 <-> {v0}, #k1 <-> {v1}, #k2 <-> {v2}, #k3 <-> {v3} }};
    fwd = bm[#k0] + bm[#k2];
    rev_ok = (bm.inv[{v1}] == #k1) && (bm.inv[{v3}] == #k3);
    dbl = bm.inv.inv[#k3];
    (fwd, rev_ok, dbl, bm.len, bm.keys.len + bm.values.len)
}};
"#
    )
}

fn gen_total_const_atom_map_case(rng: &mut SeededRng) -> String {
    let v0 = rng.gen_i64_range(-50, 150);
    let v1 = rng.gen_i64_range(-50, 150);
    let v2 = rng.gen_i64_range(-50, 150);
    let v3 = rng.gen_i64_range(-50, 150);
    let sel = rng.gen_range(4);
    format!(
        r#"
pick_tag(n: int) -> #alpha | #beta | #gamma | #delta =
    if n == 0 {{ #alpha }} else {{
        if n == 1 {{ #beta }} else {{
            if n == 2 {{ #gamma }} else {{ #delta }}
        }}
    }};

main() -> (int, int, int, bool, bool) = {{
    m = {{
        #alpha -> {v0},
        #beta -> {v1},
        #gamma -> {v2},
        #delta -> {v3}
    }};
    k = pick_tag({sel});
    got = m[k];
    sum = m[#alpha] + m[#beta] + m[#gamma] + m[#delta];
    has_a = #alpha in m;
    no_z = #omega not in m;
    (got, sum, m.len, has_a, no_z)
}};
"#
    )
}

fn gen_const_map_atom_bijection_case(rng: &mut SeededRng) -> String {
    let base = rng.gen_i64_range(1, 30) * 10;
    let v0 = base + 1;
    let v1 = base + 2;
    let v2 = base + 3;
    let v3 = base + 4;
    format!(
        r#"
main() -> (int, int, bool, bool, int, int) = {{
    m = {{ #k0 -> {v0}, #k1 -> {v1}, #k2 -> {v2}, #k3 -> {v3} }};
    fwd = m[#k1] + m[#k3];
    all_v = m.values.fold(0, (a, x) -> a + x);
    inv_m = m.inverse else {{ #collision -> Map() }};
    inv_ok = ((inv_m[{v1}] else {{ #notFound -> #bad }}) == #k1)
        && ((inv_m[{v3}] else {{ #notFound -> #bad }}) == #k3);
    miss_ok = (#k9 not in m) && ((inv_m[9999] else {{ #notFound -> #miss }}) == #miss);
    k_len = m.keys.len;
    v_len = m.values.len;
    (fwd, all_v, inv_ok, miss_ok, k_len, v_len)
}};
"#
    )
}

fn gen_const_map_string_bijection_case(rng: &mut SeededRng) -> String {
    let base = rng.gen_i64_range(100, 900);
    let a = base;
    let b = base + 7;
    let c = base + 19;
    format!(
        r#"
main() -> (int, bool, bool, int) = {{
    m = {{ "red" -> {a}, "green" -> {b}, "blue" -> {c} }};
    f_red = m["red"] else {{ #notFound -> -1 }};
    f_miss = m["cyan"] else {{ #notFound -> -99 }};
    inv_m = m.inverse else {{ #collision -> Map() }};
    roundtrip = (inv_m[f_red] else {{ #notFound -> "" }}) == "red";
    no_c = ("cyan" not in m) && ("green" in m);
    (f_red + f_miss, roundtrip, no_c, m.len)
}};
"#
    )
}

fn gen_const_map_tuple_bijection_case(rng: &mut SeededRng) -> String {
    let a = rng.gen_i64_range(1, 20);
    let b = rng.gen_i64_range(21, 40);
    let c = rng.gen_i64_range(41, 60);
    format!(
        r#"
main() -> (int, bool, bool, int) = {{
    m = {{ (1, #a) -> {a}, (2, #b) -> {b}, (3, #c) -> {c} }};
    v1 = m[(1, #a)] else {{ #notFound -> 0 }};
    v2 = m[(2, #b)] else {{ #notFound -> 0 }};
    v3 = m[(3, #c)] else {{ #notFound -> 0 }};
    inv_m = m.inverse else {{ #collision -> Map() }};
    back = inv_m[{b}] else {{ #notFound -> (0, #none) }};
    roundtrip = (back == (2, #b)) && ((2, #b) in m);
    no_d = (4, #d) not in m;
    (v1 + v2 + v3, roundtrip, no_d, m.len)
}};
"#
    )
}

fn gen_dynamic_map_inverse_collision_case(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(10, 50);
    let v0 = base;
    let v1 = base + 5;
    let v2 = base + 10;
    let dup_v = if idx % 2 == 0 { v0 } else { v1 };
    format!(
        r#"
main() -> (int, int, bool, int) = {{
    bij = Map((1, {v0}), (2, {v1}), (3, {v2}));
    inv_ok = bij.inverse else {{ #collision -> Map() }};
    k_back = inv_ok[{v1}] else {{ #notFound -> -1 }};
    col = Map((1, {v0}), (2, {v1}), (3, {dup_v}));
    inv_col = col.inverse else {{ #collision -> Map((99, 99)) }};
    hit_col = (99 in inv_col);
    (inv_ok.len, k_back, hit_col, inv_col.len)
}};
"#
    )
}

fn run_static_negative_controls() -> Result<(), Box<dyn Error>> {
    assert_compile_rejected(
        "wave5_neg_dup_bimap_key_atom",
        r#"main() -> any = { #a <-> 1, #a <-> 2 };"#,
        Some("E_DUP_BIMAP_KEY"),
    )?;
    assert_compile_rejected(
        "wave5_neg_dup_bimap_val_int",
        r#"main() -> any = { #a <-> 1, #b <-> 1 };"#,
        Some("E_DUP_BIMAP_VAL"),
    )?;
    assert_compile_rejected(
        "wave5_neg_dup_bimap_key_str",
        r#"main() -> any = { "x" <-> 1, "x" <-> 2 };"#,
        Some("E_DUP_BIMAP_KEY"),
    )?;
    assert_compile_rejected(
        "wave5_neg_dup_bimap_val_tuple",
        r#"main() -> any = { 1 <-> (#a, 2), 2 <-> (#a, 2) };"#,
        Some("E_DUP_BIMAP_VAL"),
    )?;
    assert_compile_rejected(
        "wave5_neg_removed_collect",
        r#"main() -> any { [1, 2].collect { x -> x } }"#,
        None,
    )?;
    Ok(())
}

/// Runs all 40 deterministic Family C programs + static rejection controls.
pub fn run_family_c() -> Result<FamilySummary, Box<dyn Error>> {
    run_static_negative_controls()?;
    let mut rng = SeededRng::new(0x5741_5645_3543_0003);
    let mut summary = FamilySummary::default();
    for i in 0..40 {
        let src = match i % 6 {
            0 => gen_first_class_bimap_case(&mut rng),
            1 => gen_total_const_atom_map_case(&mut rng),
            2 => gen_const_map_atom_bijection_case(&mut rng),
            3 => gen_const_map_string_bijection_case(&mut rng),
            4 => gen_const_map_tuple_bijection_case(&mut rng),
            _ => gen_dynamic_map_inverse_collision_case(&mut rng, i),
        };
        let tag = format!("wave5_c_{i:02}");
        let rep = assert_4way_program(&tag, &src)?;
        if i % 4 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?;
        }
        summary.record(rep.aot_size_bytes);
    }
    Ok(summary)
}
