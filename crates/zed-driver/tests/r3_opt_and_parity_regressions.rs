//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! and permanent R3-optimized differential oracle tests covering:
//! - Data-atom `PrefixScan` (`allow_atom_acc`),
//! - Inclusive `i64::MIN`/`i64::MAX` endpoint ranges,
//! - `rangeSummary` carrier identities (`0`, `-0.0` `0x8000000000000000`, `0r`) & nonempty sums,
//! - `Map.diff` `Tuple` vs `Array`/`Seq` equality distinction,
//! - Native `reindex`/`rekey`/`group`/`inverse`/`image`/`classes` (all 4 modes),
//! - `PrimOp::Discard` per-key failure retention (`Map`/`Array`/`Set`) and `discardTopDown`,
//! - `run_r3_opt_differential_oracle` (28-law + Weld fusion + `zed-verify` replay + optimized AOT).

use std::error::Error;

use zed_driver::{
    DriverError, MAX_STANDALONE_AOT_BYTES, OracleConfig, R3OptOracleConfig,
    run_r3_opt_differential_oracle, verify_differential,
};
use zed_verify::Grade;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    Ok(())
}

#[test]
fn map_diff_tuple_vs_array_and_signed_zero_4way_parity() -> TestRes {
    // Tuple (1, 2) vs Array [1, 2] MUST be unequal (`len == 1`), while equal controls yield `0`.
    let diff_src = r#"
main() -> int = {
    local m_tup = Map((1, (1, 2)));
    local m_arr = Map((1, [1, 2]));
    local d_diff = m_tup.diff(m_arr).len;
    local d_same_tup = m_tup.diff(Map((1, (1, 2)))).len;
    local d_same_arr = m_arr.diff(Map((1, [1, 2]))).len;
    local d_empty = Map((1, ())).diff(Map((1, []))).len;
    local d_negz = Map((1, 0.0 - 0.0)).diff(Map((1, -0.0))).len;
    d_diff * 1000 + d_same_tup * 100 + d_same_arr * 10 + d_empty + d_negz
};
"#;
    // d_diff=1, d_same_tup=0, d_same_arr=0, d_empty=1, d_negz=1 => 1002.
    assert_4way("diff_tuple_vs_array_4way", diff_src, "int:1002")?;
    Ok(())
}

#[test]
fn range_summary_empty_neg_zero_rat_int_and_endpoints_4way_parity() -> TestRes {
    // 1. Empty `[f64]` slice MUST return bit-exact IEEE `-0.0` (`0x8000000000000000`) 4-way.
    let empty_f64_src = r#"
main() -> f64 = {
    local xs: [f64] = [];
    xs.rangeSummary(0, 0)
};
"#;
    assert_4way(
        "range_summary_empty_f64_neg_zero",
        empty_f64_src,
        "f64:0x8000000000000000",
    )?;

    // 2. Empty sub-slice of non-empty `[f64]` MUST also return bit-exact `-0.0`.
    let sub_empty_f64_src = r#"
main() -> f64 = [1.5, 2.5].rangeSummary(1, 1);
"#;
    assert_4way(
        "range_summary_nonempty_f64_empty_slice",
        sub_empty_f64_src,
        "f64:0x8000000000000000",
    )?;

    // 3. Empty `[int]` -> `int:0`, empty `[rat]` -> `rat:0/1`, unannotated `[]`, and union receivers.
    let int_empty_src = r#"
main() -> int = {
    local xs: [int] = [];
    xs.rangeSummary(0, 0)
};
"#;
    assert_4way("range_summary_empty_int", int_empty_src, "int:0")?;

    let rat_empty_src = r#"
main() -> int | f64 | rat = [0.5r].rangeSummary(0, 0);
"#;
    assert_4way("range_summary_empty_rat", rat_empty_src, "rat:0/1")?;

    let unannotated_empty_src = r#"
main() -> int | f64 = ([]).rangeSummary(0, 0);
"#;
    assert_4way(
        "range_summary_unannotated_empty",
        unannotated_empty_src,
        "int:0",
    )?;

    let union_recv_src = r#"
pick(b: bool) -> [f64] | #err = if b { [1.5] } else { #err };
main() -> f64 | #err = pick(true).rangeSummary(0, 0);
"#;
    assert_4way(
        "range_summary_union_receiver",
        union_recv_src,
        "f64:0x8000000000000000",
    )?;

    let union_elem_src = r#"
pick_elem(b: bool) -> f64 | #err = if b { 1.5 } else { #err };
main() -> int | f64 | #err = [pick_elem(true)].rangeSummary(0, 0);
"#;
    assert_4way(
        "range_summary_union_elem_carrier",
        union_elem_src,
        "f64:0x8000000000000000",
    )?;

    // 4. Inclusive `i64::MAX..=i64::MAX` & `(i64::MAX - 2)..=i64::MAX` range expansion 4-way.
    let endpoint_src = r#"
main() -> int = {
    local r1 = 9223372036854775807..=9223372036854775807;
    local r2 = 9223372036854775805..=9223372036854775807;
    local v1 = r1.orderedValues;
    local v2 = r2.orderedValues;
    v1.len * 10 + v2.len
};
"#;
    assert_4way("inclusive_i64_max_endpoint_4way", endpoint_src, "int:13")?;

    // 5. Zero-arg `Seq()`, zero-arg `Map()`, and array `.group(x -> x mod 2)` 4-way parity.
    let zero_arg_and_group_src = r#"
main() -> int = {
    local s0 = Seq();
    local m0 = Map();
    local g = [1, 2, 3, 4].group(x -> x mod 2);
    local evens = g[0] else #notFound -> Map();
    local odds = g[1] else #notFound -> Map();
    s0.len * 100 + m0.len * 10 + evens.len * 2 + odds.len
};
"#;
    assert_4way(
        "zero_arg_seq_map_and_array_group_4way",
        zero_arg_and_group_src,
        "int:6",
    )?;
    Ok(())
}

#[test]
fn native_remap_group_inverse_image_classes_and_pipelines_4way_parity() -> TestRes {
    // 1. Multi-stage pipeline: `[1, 2, 3].map(x -> x + 1).scan(0, (+))` -> `[2, 5, 9]`.
    let pipe_src = r#"
main() -> int = {
    local s = [1, 2, 3].map(x -> x + 1).orderedValues.scan(0, (a, b) -> a + b);
    (s[0] else #outOfBounds -> 0) * 100
        + (s[1] else #outOfBounds -> 0) * 10
        + (s[2] else #outOfBounds -> 0)
};
"#;
    assert_4way("map_then_scan_4way", pipe_src, "int:259")?;

    // 2. `rekey`, `group`, `inverse` (bijective + `#collision`), and `image` 4-way.
    let remap_src = r#"
main() -> int = {
    local m = Map((1, 10), (2, 20), (3, 10));
    local r = m.rekey(k -> k + 100);
    local g = m.group(v -> v);
    local m_bij = Map((1, 10), (2, 20));
    local inv = m_bij.inverse else #collision -> Map();
    local inv_col = m.inverse;
    local col_hit = inv_col else #collision -> Map((0, 99));
    local img = m.image;
    local a = r[102] else #notFound -> 0;
    local b = inv[20] else #notFound -> 0;
    local c = col_hit[0] else #notFound -> 0;
    a + b + c + g.len + img.len
};
"#;
    // a=20, b=2, c=99, g.len=2, img.len=2 => 125.
    assert_4way("remap_rekey_group_inverse_image_4way", remap_src, "int:125")?;

    // 3. `classes` across all 4 input modes (`PairSeq`, `PairSet`, `LinkMap`, `AdjMap`).
    let classes_src = r#"
main() -> int = {
    local c1 = classes([(3, 1), (1, 2), (5, 4)]);
    local c2 = classes(Set((3, 1), (1, 2)));
    local c3 = classes(Map((3, 1), (1, 2)));
    local c4 = classes(Map((1, [2, 3]), (4, [5])));
    local s1 = c1[1] else #notFound -> Map();
    local s4 = c4[4] else #notFound -> Map();
    c1.len * 1000 + c2.len * 100 + c3.len * 10 + c4.len + s1.len * 10000 + s4.len * 100000
};
"#;
    // s4.len=2 (200000), s1.len=3 (30000), c1.len=2 (2000), c2.len=1 (100), c3.len=1 (10), c4.len=2 (2) => 232112.
    assert_4way("classes_all_four_modes_4way", classes_src, "int:232112")?;
    Ok(())
}

#[test]
fn discard_per_key_failure_retention_and_top_down_4way_parity() -> TestRes {
    // 1. `Map.where` and `[T].filter` retain per-key/slot failure atoms (`#divByZero`).
    let map_retain_src = r#"
main() -> int = {
    local m = Map((1, 10), (2, 0), (3, 2));
    local f = m.where(v -> (10 div v) > 2);
    local k1 = f[1] else #notFound -> 0 else #divByZero -> -1;
    local k2 = f[2] else #notFound -> 0 else #divByZero -> 77;
    local k3 = f[3] else #notFound -> 0 else #divByZero -> -1;
    k1 * 100 + k2 + k3
};
"#;
    // f = {2 => #divByZero, 3 => 2}: k1 = 0, k2 = 77, k3 = 2 => 79.
    assert_4way("discard_map_per_key_failure_4way", map_retain_src, "int:79")?;

    let seq_retain_src = r#"
main() -> int = {
    local xs = [10, 0, 2].filter(v -> (10 div v) > 2);
    local e0 = xs[0] else #outOfBounds -> 0 else #divByZero -> 55;
    local e1 = xs[1] else #outOfBounds -> 0 else #divByZero -> 99;
    local n = xs.len else #divByZero -> -1;
    n * 1000 + e0 * 10 + e1
};
"#;
    // xs = [#divByZero, 2], len=2, e0=55, e1=2 => 2000 + 550 + 2 = 2552.
    assert_4way(
        "discard_seq_per_slot_failure_4way",
        seq_retain_src,
        "int:2552",
    )?;

    // 2. `Set(T).filter` retains `#divByZero` per key 4-way (`0 => #divByZero, 2 => 2`).
    let set_retain_src = r#"
main() -> Set(int | #divByZero) = Set(10, 0, 2).filter(v -> (10 div v) > 2);
"#;
    let set_rep = verify_differential(
        "discard_set_per_elem_failure_4way",
        set_retain_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(set_rep.kernel_canonical, set_rep.jit_pre_pe_canonical);
    assert_eq!(set_rep.jit_pre_pe_canonical, set_rep.jit_post_pe_canonical);
    assert_eq!(set_rep.jit_post_pe_canonical, set_rep.aot_canonical);
    assert!(set_rep.aot_canonical.starts_with("map:{int:0=>atom:"));
    assert!(set_rep.aot_canonical.ends_with(",int:2=>int:2}"));

    // 3. `discardTopDown` preserves emptied inner map level under outer key `2`.
    let td_src = r#"
top_down_filter(nested: Map(int, Map(int, int | #err))) -> Map(int, Map(int, int | #err)) =
    discardTopDown(nested, (k, v) -> v is not #err);

main() -> int = {
    local nested: Map(int, Map(int, int | #err)) = Map(
        (1, Map((10, 5), (11, #err))),
        (2, Map((20, #err))),
    );
    local out = top_down_filter(nested);
    local m1 = out[1] else #notFound -> Map();
    local m2 = out[2] else #notFound -> Map((0, 99));
    local has2 = if 2 in out { 1 } else { 0 };
    local v10 = m1[10] else #notFound -> 0 else #err -> -1;
    out.len * 1000 + has2 * 100 + m1.len * 10 + m2.len + v10
};
"#;
    // out.len=2, has2=1, m1.len=1, m2.len=0, v10=5 => 2115.
    assert_4way("discard_top_down_preserve_empty_4way", td_src, "int:2115")?;

    // 4. `#boundary` predicate keeps `(k, k)` in both `Map.where` and `Set.filter` 4-way.
    let boundary_src = r#"
main() -> int | #boundary = {
    local m = Map((1, 10), (2, 0), (3, -5)).where(v -> if v > 0 { true } else { if v == 0 { #boundary } else { false } });
    local s = Set(1, 2, 3).filter(x -> if x == 2 { #boundary } else { x == 1 });
    local v1 = m[1] else #notFound -> -1;
    local v2 = m[2] else #notFound -> -1;
    local has3 = if 3 in m { 1 } else { 0 };
    local s_has1 = if 1 in s { 1 } else { 0 };
    local s_has2 = if 2 in s { 1 } else { 0 };
    local s_has3 = if 3 in s { 1 } else { 0 };
    m.len * 10000 + s.len * 1000 + v1 * 100 + v2 * 10 + has3 + s_has1 * 4 + s_has2 * 2 + s_has3
};
"#;
    assert_4way(
        "discard_boundary_map_and_set_4way",
        boundary_src,
        "int:23026",
    )?;

    // 5. `discardTopDown` descends into nested `Set` and finite `Range` sub-families 4-way.
    let td_nested_src = r#"
filter_sets(nested: Map(int, Set(int | #err))) -> Map(int, Map(int | #err, int | #err)) =
    discardTopDown(nested, (k, v) -> v is not #err);

filter_ranges(nested: Map(int, Range(int))) -> Map(int, int ->? int) =
    discardTopDown(nested, (k, v) -> true);

main() -> int = {
    local m_set: Map(int, Set(int | #err)) = Map((1, Set(10, #err)), (2, Set(#err)));
    local out_set = filter_sets(m_set);
    local s1 = out_set[1] else #notFound -> Map();
    local s2 = out_set[2] else #notFound -> Map((0, 99));
    local m_rng: Map(int, Range(int)) = Map((1, 1..=3), (2, 10..=11));
    local out_rng = filter_ranges(m_rng);
    local r1 = out_rng[1] else #notFound -> Map();
    local r2 = out_rng[2] else #notFound -> Map();
    local v12 = r1[2] else #notFound -> 0;
    local v21 = r2[11] else #notFound -> 0;
    out_set.len * 10000 + s1.len * 1000 + s2.len * 100 + v12 * 10 + v21
};
"#;
    // out_set.len=2, s1.len=1, s2.len=0, v12=2, v21=11 => 21031.
    assert_4way(
        "discard_top_down_nested_set_and_range_4way",
        td_nested_src,
        "int:21031",
    )?;
    let td_rng_full_src = r#"
filter_ranges(nested: Map(int, Range(int))) -> Map(int, int ->? int) =
    discardTopDown(nested, (k, v) -> true);

main() -> Map(int, int ->? int) = filter_ranges(Map((1, 1..=2), (2, 10..=11)));
"#;
    assert_4way(
        "discard_top_down_nested_range_exact_map_4way",
        td_rng_full_src,
        "map:{int:1=>map:{int:1=>int:1,int:2=>int:2},int:2=>map:{int:10=>int:10,int:11=>int:11}}",
    )?;
    Ok(())
}

#[test]
fn r3_opt_differential_oracle_proves_rewrites_and_rejects_negative_controls() -> TestRes {
    // 1. Algebraic laws + constant identities that trigger `zed-opt` rewrites (`steps_applied >= 1`),
    //    strictly replayed in `zed-verify` (`Grade::Proved`) and executed in BOTH optimized JIT
    //    and optimized stripped `< 1 MB` AOT ELF matching original unoptimized `zed-kernel`.
    let opt_src = r#"
compute(x: int) -> int = {
    local a = (x + 0) * 1;
    local b = (a - 0) + (x - x);
    local c = if true { b + 10 } else { 999 };
    c + 0
};

main() -> int = compute(32);
"#;
    let cfg = R3OptOracleConfig {
        min_steps_applied: 1,
        ..R3OptOracleConfig::default()
    };
    let rep = run_r3_opt_differential_oracle("r3_opt_alg_laws", opt_src, &cfg)?;
    assert!(
        rep.steps_applied >= 1,
        "expected >= 1 verified rewrite step, got {rep:?}"
    );
    assert_eq!(rep.verify_grade, Grade::Proved);
    assert_eq!(rep.kernel_canonical, "int:42");
    assert_eq!(rep.pre_opt_jit_canonical, "int:42");
    assert_eq!(rep.post_opt_jit_canonical, "int:42");
    assert_eq!(rep.post_opt_aot_canonical, "int:42");
    assert!(rep.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);

    // 2. Relaxed replay mode also succeeds cleanly on a no-op module (`min_steps_applied: 0`).
    let relaxed_cfg = R3OptOracleConfig {
        strict_replay: false,
        min_steps_applied: 0,
        ..R3OptOracleConfig::default()
    };
    let rep2 = run_r3_opt_differential_oracle("r3_opt_noop", "main() -> int = 7;\n", &relaxed_cfg)?;
    assert_eq!(rep2.verify_grade, Grade::Proved);
    assert_eq!(rep2.post_opt_aot_canonical, "int:7");

    // 3. Negative controls: unmet `min_steps_applied`, missing `main`, and compile error MUST fail.
    let unmet = run_r3_opt_differential_oracle(
        "r3_opt_unmet_steps",
        "main() -> int = 7;\n",
        &R3OptOracleConfig {
            min_steps_applied: 99,
            ..R3OptOracleConfig::default()
        },
    );
    assert!(
        matches!(unmet, Err(DriverError::OracleMismatch { .. })),
        "expected OracleMismatch when min_steps_applied is unmet, got {unmet:?}"
    );

    let no_main = run_r3_opt_differential_oracle(
        "r3_opt_no_main",
        "helper(x: int) -> int = x + 1;\n",
        &R3OptOracleConfig::default(),
    );
    assert!(matches!(no_main, Err(DriverError::MissingEntry)));

    let bad_src = run_r3_opt_differential_oracle(
        "r3_opt_bad_src",
        "main() -> bool = 1;\n",
        &R3OptOracleConfig::default(),
    );
    assert!(matches!(bad_src, Err(DriverError::CompileFailed { .. })));
    Ok(())
}

#[test]
fn r3_r2_t1_law7_law10_law25_end_to_end_4way_and_opt_parity() -> TestRes {
    // 1. Law 7: empty & non-empty atom-step scans (`[int] | #stepErr`) must keep
    //    exact collection shape (`[]` -> len 0, NOT scalar init `0`!) pre- vs post-opt.
    let law7_src = r#"
scan_pos(xs: [int]) -> [int] | #stepErr =
    xs.scan(0, (a, b) -> if b < 0 { #stepErr } else { a + b });

main() -> int = {
    local empty_xs: [int] = [];
    local fallback: [int] = [];
    local s_empty: [int] | #stepErr = empty_xs.scan(0, (a, b) -> if b < 0 { #stepErr } else { a + b });
    local s_full = scan_pos([1, 2, 3]);
    local s_fail = scan_pos([1, -2, 3]);
    local e_arr: [int] = s_empty else #stepErr -> fallback;
    local f_arr: [int] = s_full else #stepErr -> fallback;
    local fail_hit: [int] = s_fail else #stepErr -> [9];
    local f2 = f_arr[2] else #outOfBounds -> -1;
    local fail0 = fail_hit[0] else #outOfBounds -> -1;
    e_arr.len * 1000 + f_arr.len * 100 + f2 * 10 + fail0
};
"#;
    let cfg0 = R3OptOracleConfig {
        min_steps_applied: 0,
        ..R3OptOracleConfig::default()
    };
    let rep7 = run_r3_opt_differential_oracle("r3_r2_law7_union_scan", law7_src, &cfg0)
        .map_err(|e| format!("law7: {e}"))?;
    assert_eq!(rep7.verify_grade, Grade::Proved);
    assert_eq!(rep7.kernel_canonical, "int:369");
    assert_eq!(rep7.pre_opt_jit_canonical, "int:369");
    assert_eq!(rep7.post_opt_jit_canonical, "int:369");
    assert_eq!(rep7.post_opt_aot_canonical, "int:369");
    assert!(rep7.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2. Law 10: `[1e8, 1.0, 1.0, 1.0]` and `[1e16, 1.0, 1.0, 1.0]` with `-0.0` float
    //    canonical balanced-tree grouping preserve exact IEEE-754 bits pre- vs post-opt.
    let law10_src = r#"
main() -> ([f64], [f64]) = (
    [100000000.0, 1.0, 1.0, 1.0].map(x -> x * 1.0).orderedValues.scan(-0.0, (+), #canonicalTree),
    [10000000000000000.0, 1.0, 1.0, 1.0].map(x -> x * 1.0).orderedValues.scan(-0.0, (+), #canonicalTree),
);
"#;
    let rep10 = run_r3_opt_differential_oracle("r3_r2_law10_float_canon", law10_src, &cfg0)
        .map_err(|e| format!("law10: {e}"))?;
    assert_eq!(rep10.verify_grade, Grade::Proved);
    assert_eq!(rep10.kernel_canonical, rep10.pre_opt_jit_canonical);
    assert_eq!(rep10.pre_opt_jit_canonical, rep10.post_opt_jit_canonical);
    assert_eq!(rep10.post_opt_jit_canonical, rep10.post_opt_aot_canonical);
    assert!(rep10.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 3. Law 25: `Set(10, 11).group(x -> x mod 2)[0]` preserves identical Map bucket
    //    representation pre- vs post-opt across all 4 engines.
    let law25_src = r#"
main() -> int ->? int = Set(10, 11).group(x -> x mod 2)[0] else #notFound -> Map();
"#;
    let rep25 = run_r3_opt_differential_oracle("r3_r2_law25_set_group", law25_src, &cfg0)
        .map_err(|e| format!("law25: {e}"))?;
    assert_eq!(rep25.verify_grade, Grade::Proved);
    assert_eq!(rep25.kernel_canonical, "map:{int:10=>int:10}");
    assert_eq!(rep25.pre_opt_jit_canonical, "map:{int:10=>int:10}");
    assert_eq!(rep25.post_opt_jit_canonical, "map:{int:10=>int:10}");
    assert_eq!(rep25.post_opt_aot_canonical, "map:{int:10=>int:10}");
    assert!(rep25.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
