//! Family 3 (20 programs): `BiMap` (`K <-> V`) literals, `.inv` / `.inv.inv`,
//! overwrite collision cleanup, and duplicate-key/duplicate-value static rejection
//! (`E_DUP_BIMAP_KEY` / `E_DUP_BIMAP_VAL`).

use super::harness::{TestRes, assert_diagnostic_code};
use super::prng::{FuzzProgram, Rng};

/// Family 3 (20 programs): BiMap literals (atoms, ints, strings, tuples), `.inv` /
/// `.inv.inv` involution, `.len`, `.keys`, `.values`, membership `in`, and overwrite
/// collision cleanup via map/bimap updates.
pub fn gen_family3_bimap_bijection(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let base = rng.gen_i64_range(10, 200);
        let k0 = base;
        let k1 = base + 1;
        let k2 = base + 2;
        let k3 = base + 3;
        let v0 = base * 3 + 1;
        let v1 = base * 3 + 2;
        let v2 = base * 3 + 3;
        let v3 = base * 3 + 4;
        let src = match idx % 4 {
            0 => format!(
                r#"local OPS: (#add | #sub | #mul | #div) <-> ({v0} | {v1} | {v2} | {v3}) = {{
  #add <-> {v0},
  #sub <-> {v1},
  #mul <-> {v2},
  #div <-> {v3}
}};

main() -> (int, bool, int) {{
  fwd = OPS[#add] + OPS[#mul];
  inv_m = OPS.inv;
  round = inv_m[{v1}] == #sub && inv_m[{v3}] == #div;
  dbl = OPS.inv.inv[#sub];
  (fwd + dbl, round && (#add in OPS) && ({v0} in inv_m), OPS.len)
}}
"#
            ),
            1 => format!(
                r#"make_bi() -> ({k0} | {k1} | {k2}) <-> ({v0} | {v1} | {v2}) = {{
  {k0} <-> {v0},
  {k1} <-> {v1},
  {k2} <-> {v2}
}};

main() -> (int, int, int) {{
  b = make_bi();
  bi = b.inv;
  r0 = bi[b[{k0}]];
  r1 = bi[b[{k1}]];
  r2 = bi[b[{k2}]];
  (r0 + r1 + r2, b.len + bi.len, b.keys.len + b.values.len)
}}
"#
            ),
            2 => format!(
                r#"main() -> (int, int, bool) {{
  m = {{ "alpha_{idx}" <-> {v0}, "beta_{idx}" <-> {v1}, "gamma_{idx}" <-> {v2} }};
  a = m["alpha_{idx}"] else #notFound -> 0;
  miss = m["missing_{idx}"] else #notFound -> -1;
  inv_hit = m.inv[{v1}] else #notFound -> "";
  (a + miss, m.len, inv_hit == "beta_{idx}")
}}
"#
            ),
            _ => format!(
                r#"// Dynamic map/bimap overwrite + collision cleanup check.
bimap_put(
  fwd: Map(int, int),
  rev: Map(int, int),
  k: int,
  v: int
) -> (Map(int, int), Map(int, int)) {{
  rev1 = match fwd[k] {{
    #notFound -> rev,
    old_v -> rev.remove(old_v)
  }};
  fwd1 = match rev1[v] {{
    #notFound -> fwd,
    old_k -> fwd.remove(old_k)
  }};
  (fwd1.set(k, v), rev1.set(v, k))
}}

main() -> (int, int, bool) {{
  f0 = {{ {k0} -> {v0}, {k1} -> {v1}, {k2} -> {v2} }};
  r0 = {{ {v0} -> {k0}, {v1} -> {k1}, {v2} -> {k2} }};
  // Overwrite {k0} with {v1}: must evict old reverse {v0} and old key {k1}.
  (f1, r1) = bimap_put(f0, r0, {k0}, {v1});
  // Insert fresh pair ({k3}, {v3}).
  (f2, r2) = bimap_put(f1, r1, {k3}, {v3});
  ok_evict = !({k1} in f2) && !({v0} in r2);
  ok_inv = (r2[f2[{k0}] else #notFound -> 0] else #notFound -> -1) == {k0}
    && (r2[f2[{k3}] else #notFound -> 0] else #notFound -> -1) == {k3};
  (f2.len, r2.len, ok_evict && ok_inv)
}}
"#
            ),
        };
        out.push(FuzzProgram {
            tag: format!("w10_f3_bimap_{idx:02}"),
            category: "f3_bimap_bijection",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}

/// Verifies fail-closed static duplicate-key (`E_DUP_BIMAP_KEY`) and duplicate-value
/// (`E_DUP_BIMAP_VAL`) rejection across atoms, ints, strings, booleans, and tuples.
pub fn verify_bimap_duplicate_diagnostics() -> TestRes {
    let dup_keys = [
        ("dup_key_atom", "f() = { #add <-> 0, #add <-> 1 };\n"),
        ("dup_key_int", "f() = { 7 <-> #a, 7 <-> #b };\n"),
        ("dup_key_str", "f() = { \"k\" <-> 1, \"k\" <-> 2 };\n"),
        ("dup_key_bool", "f() = { true <-> 1, true <-> 2 };\n"),
        ("dup_key_tuple", "f() = { (1, 2) <-> #x, (1, 2) <-> #y };\n"),
    ];
    for (tag, src) in dup_keys {
        assert_diagnostic_code(tag, src, "E_DUP_BIMAP_KEY")?;
    }

    let dup_vals = [
        ("dup_val_atom", "f() = { 1 <-> #same, 2 <-> #same };\n"),
        ("dup_val_int", "f() = { #add <-> 42, #sub <-> 42 };\n"),
        ("dup_val_str", "f() = { 1 <-> \"dup\", 2 <-> \"dup\" };\n"),
        ("dup_val_bool", "f() = { 1 <-> false, 2 <-> false };\n"),
        ("dup_val_tuple", "f() = { #a <-> (3, 4), #b <-> (3, 4) };\n"),
    ];
    for (tag, src) in dup_vals {
        assert_diagnostic_code(tag, src, "E_DUP_BIMAP_VAL")?;
    }
    Ok(())
}
