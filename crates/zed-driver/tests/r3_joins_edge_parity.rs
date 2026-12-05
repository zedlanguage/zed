//! Comprehensive 4-way differential edge-case and surface diagnostic suite for
//! `R3-02b2` (`join-codegen`): 1-arg synthesized-identity scans across all
//! algebraic monoids + Blelloch `#parallel` + IEEE `f64` exclusive canonical
//! trees, `ReverseOnly` order pruning, free-function `join3`/`diff`,
//! `#assertEmpty` runtime traps, tied interval endpoints, and negative surface
//! diagnostics.

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want_canon: Option<&str>) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    if let Some(want) = want_canon {
        assert_eq!(rep.aot_canonical, want, "canonical mismatch on `{tag}`");
    }
    Ok(())
}

fn assert_has_diag_errors(tag: &str, src: &str) -> TestRes {
    let res = compile_source(tag, src, CompileConfig::default());
    let failed = match res {
        Err(_) => true,
        Ok(compiled) => compiled.has_errors(),
    };
    assert!(failed, "expected compile diagnostics for `{tag}`");
    Ok(())
}

#[test]
fn r3_one_arg_scans_all_monoids_and_parallel_f64_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local xs: [int] = [3, 1, 4, 2];
    local s_add = xs.scanExclusive((+));
    local s_mul = xs.scanExclusive((*));
    local s_min_n = xs.scan(100, min, #parallel);
    local s_min_l = xs.scan(100, (a, b) -> min(a, b), #parallel);
    local s_max_n = xs.scan(-100, max, #parallel);
    local s_max_l = xs.scan(-100, (a, b) -> max(a, b), #parallel);

    local bs: [bool] = [true, false, true];
    local b_and = bs.scanExclusive((&&));
    local b_or = [false, true, false].scanExclusive((||));
    local p_or = [false, true, false].scan(false, (||), #parallel);

    local fs: [f64] = [2.0, -0.0, 0.0, 5.0];
    local f_add_ex = fs.scanExclusive((+));
    local fs2: [f64] = [2.0, 3.0, 0.5];
    local f_mul_ex = fs2.scanExclusive((*));
    local f_mul_inc = fs2.scan(1.0, (*), #canonicalTree);

    local ss = ["a", "b", "c"];
    local s_cat = ss.scanExclusive((++));
    local rs: [rat] = [1r, 2r];
    local r_add = rs.scanExclusive((a, b) -> a + b);
    local rs2: [rat] = [2r, 3r];
    local r_mul = rs2.scanExclusive((a, b) -> a * b);

    local f3 = f_add_ex[3] else #outOfBounds -> 0.0;
    local fm2 = f_mul_ex[2] else #outOfBounds -> 0.0;
    local fi2 = f_mul_inc[2] else #outOfBounds -> 0.0;
    local sc0 = s_cat[0] else #outOfBounds -> "x";
    local sc2 = s_cat[2] else #outOfBounds -> "x";
    local ra1 = r_add[1] else #outOfBounds -> 0r;
    local rm1 = r_mul[1] else #outOfBounds -> 0r;
    local ba0 = b_and[0] else #outOfBounds -> false;
    local ba2 = b_and[2] else #outOfBounds -> true;
    local bo0 = b_or[0] else #outOfBounds -> true;
    local bo2 = b_or[2] else #outOfBounds -> false;
    local po1 = p_or[1] else #outOfBounds -> false;

    local ok_f = if f3 == 2.0 && fm2 == 6.0 && fi2 == 3.0 { 1 } else { 0 };
    local ok_s = if sc0 == "" && sc2 == "ab" && ra1 == 1r && rm1 == 2r { 1 } else { 0 };
    local ok_b = if ba0 && !ba2 && !bo0 && bo2 && po1 { 1 } else { 0 };
    (s_add[3] + s_mul[3] + s_min_n[3] + s_min_l[3] + s_max_n[3] + s_max_l[3]
        + ok_f + ok_s + ok_b) else #outOfBounds -> 0
};
"#;
    assert_4way("r3_one_arg_scans_all_monoids", src, None)
}

#[test]
fn r3_seq_reverse_only_slices_and_pam_len_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local strict_seq = (1..=5).orderedValues;
    local rev_pruned = strict_seq.sortByDesc(x -> x);
    local asc_pruned = rev_pruned.sortBy(x -> x);

    local s = Seq(30, 10, 20);
    local s_sorted = s.sort();
    local s_len = s_sorted.len;
    local s_pushed = s_sorted.push(40);
    local s_idx = s_sorted[1] else #outOfBounds -> 0;

    local cat_arr = Seq(1, 2).concat([3, 4]);
    local b_sl = Bytes(10, 20, 30, 40).slice(1, 3);
    local r_sl = (10..<20).slice(2, 5);
    local r_sl2 = (10..<20).slice(1..=3);
    local empty_s: [int] = [];
    local empty_sum = empty_s.rangeSummary(0, 0);
    local big_a = 5000000000000000000;
    local big_sum = Seq(big_a, big_a).rangeSummary(0, 2);
    local big_ok = if big_sum == big_a + big_a { 1000 } else { 0 };

    local m_sorted = Map((3, 30), (1, 10), (2, 20)).sort();
    local m_ov = m_sorted.orderedValues;

    local ok_b = if b_sl == Bytes(20, 30) { 100 } else { 0 };
    local ok_r1 = if r_sl.len == 3 { 200 } else { 0 };
    local ok_r2 = if r_sl2.len == 3 { 400 } else { 0 };
    (rev_pruned[0] + asc_pruned[0] + s_len + s_pushed[3] + s_idx
        + cat_arr[3] + empty_sum + big_ok + m_ov[0] + ok_b + ok_r1 + ok_r2) else #outOfBounds -> 0
};
"#;
    assert_4way("r3_seq_reverse_only_slices_pam_len", src, None)
}

#[test]
fn r3_free_joins_2arg_handlers_assert_empty_and_interval_ties_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local a = Map((1, 10), (2, 20));
    local b = Map((2, 200), (3, 300));
    local m1 = Map((1, 10));
    local m2 = Map((1, 20));
    local j_free = join3(a, b, #keep, #keep, #keep, (k, va) -> k + va, (va, vb) -> va + vb, (k, vb) -> k + vb);
    local j_ae = join3(m1, m2, #assertEmpty, #keep, #assertEmpty, _l -> 0, (va, vb) -> va + vb, _r -> 0)
        else #assertEmpty -> Map((1, 0));
    local j_ae_trap = join3(a, b, #assertEmpty, #keep, #drop, _l -> 0, (va, vb) -> va + vb, _r -> 0)
        else #assertEmpty -> Map((0, 77));

    local d_free = diff(a, b, #symmetric);
    local d_set = diff(Set(1, 2), Set(2, 3), #symmetric);
    local z_trap = zipN(a, b) else #assertEmpty -> Map((0, (9, 9)));

    local iv_l = Seq((1, 5, 10), (1, 3, 20), (1, 3, 15), (6, 9, 30));
    local iv_r = Seq((5, 8, 100), (1, 2, 200), (1, 2, 150));
    local ij_closed = intervalJoin(iv_l, iv_r, #closed);
    local ij_half = intervalJoin(iv_l, iv_r, #halfOpen);

    local ru = rangeUnion(Seq((1, 10), (2, 5), (4, 12)), Seq((10, 15), (20, 25)));
    local ri = rangeIntersect(Seq((1, 10), (12, 20)), Seq((0, 5), (5, 15), (18, 25)));
    local rd = rangeDiff(Seq((1, 20), (30, 40)), Seq((5, 10), (15, 25), (30, 40)));

    local v_j1 = j_free[1] else #notFound -> 0;
    local v_j2 = j_free[2] else #notFound -> 0;
    local v_j3 = j_free[3] else #notFound -> 0;
    local v_ae = j_ae[1] else #notFound -> 0;
    local v_trap = j_ae_trap[0] else #notFound -> 0;
    local v_z = (z_trap[0] else #notFound -> (0, 0))[0];
    v_j1 + v_j2 + v_j3 + v_ae + v_trap + v_z
        + d_free.len + d_set.len + ij_closed.len + ij_half.len
        + ru.len + ri.len + rd.len
};
"#;
    assert_4way("r3_free_joins_2arg_interval_ties", src, None)
}

#[test]
fn r3_surface_negative_diagnostics_coverage() -> TestRes {
    assert_has_diag_errors(
        "neg_concat_non_seq",
        "main() -> int = { _ = Seq(1, 2).concat(42); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_concat_arity",
        "main() -> int = { _ = Seq(1, 2).concat(); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_rsum_non_range",
        r#"main() -> int = { _ = Seq(1, 2).rangeSummary("bad"); 0 };"#,
    )?;
    assert_has_diag_errors(
        "neg_rsum_arity",
        "main() -> int = { _ = Seq(1, 2).rangeSummary(0, 1, 2); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join3_arity",
        "main() -> int = { _ = join3(Map((1, 2)), Map((1, 3))); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join3_both_arity",
        "main() -> int = { _ = join3(Map((1, 2)), Map((1, 3)), #drop, #keep, #drop, _l -> 0, a -> a, _r -> 0); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join3_non_coll",
        "main() -> int = { _ = join3(1, 2, #drop, #keep, #drop, _l -> 0, (a, b) -> a + b, _r -> 0); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join_incompat_keys",
        r#"main() -> int = { _ = Map((1, 2)).join(Map(("a", 3))); 0 };"#,
    )?;
    assert_has_diag_errors(
        "neg_diff_arity",
        "main() -> int = { _ = diff(Map((1, 2))); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_diff_non_coll",
        "main() -> int = { _ = diff(1, 2, #symmetric); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_interval_arity",
        "main() -> int = { _ = intervalJoin(Seq((1, 2, 3))); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_interval_bad_mode",
        "main() -> int = { _ = intervalJoin(Seq((1, 2, 3)), Seq((1, 2, 3)), #bogus); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_interval_non_triple",
        "main() -> int = { _ = intervalJoin(Seq(1, 2), Seq(3, 4)); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_range_alg_arity",
        "main() -> int = { _ = rangeUnion(Seq((1, 2))); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_range_alg_non_pair",
        "main() -> int = { _ = rangeUnion(Seq(1, 2), Seq(3, 4)); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join_n_too_few",
        "main() -> int = { _ = joinN(Map((1, 2))); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join3_ill_typed_both_2arg",
        "main() -> int = { _ = Map((1, 10)).join3(Map((1, 20)), #drop, #keep, #drop, (x: int) -> x, (a: str, b: str) -> a ++ b, (y: int) -> y); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_join3_ill_typed_both_3arg",
        "main() -> int = { _ = Map((1, 10)).join3(Map((1, 20)), #drop, #keep, #drop, (x: int) -> x, (k: str, a: int, b: int) -> a + b, (y: int) -> y); 0 };",
    )?;
    assert_has_diag_errors(
        "neg_range_union_f64_nan",
        "f(x: f64) -> int = { _ = rangeUnion(Seq((x, 2.0)), Seq((2.0, 3.0))); 0 };\nmain() -> int = f(1.0);",
    )?;
    assert_has_diag_errors(
        "neg_range_union_mixed_pair",
        r#"main() -> int = { _ = rangeUnion(Seq((1, "a")), Seq((2, "b"))); 0 };"#,
    )?;
    assert_has_diag_errors(
        "neg_range_union_incompat_sides",
        r#"main() -> int = { _ = rangeUnion(Seq((1, 2)), Seq(("a", "b"))); 0 };"#,
    )?;
    // Cover SeqOrderPlan::MapOrder pass-through in zed-check kernel lowering.
    let mut interner = zed_intern::Interner::new();
    let elab_map = zed_check::elab::elaborate_module_source(
        zed_span::FileId(0),
        "main() -> int = { local s = Seq(30, 10, 20).sort().map(x -> x + 1); s[0] else #outOfBounds -> 0 };",
        &mut interner,
    );
    assert!(elab_map.is_ok());
    Ok(())
}

#[test]
fn r3_verifier_round1_parity_regressions() -> TestRes {
    let src = r#"
keep_pair(i: int, v: int) -> bool = i >= 1 && v >= 20;

main() -> int = {
    local d_zero = Map((1, -0.0)).diff(Map((1, 0.0)));
    local d_nan = Map((1, 0.0 / 0.0)).diff(Map((1, 0.0 / 0.0)));
    local flt = Seq(10, 20, 30).filter(keep_pair);
    local fs: [f64] = [1.0, 2.0, 3.0, 4.0];
    local fb: [f64] = [9.0];
    local seq_err = fs.scan(0.0, (a, b) -> if b == 2.0 { #boom } else { a + b }, #sequential)
        else #boom -> fb;
    local tree_sum = fs.scan(0.0, (+), #canonicalTree);
    local t0 = seq_err[0] else #outOfBounds -> 0.0;
    local ts3 = tree_sum[3] else #outOfBounds -> 0.0;
    local ok_t = if t0 == 9.0 && ts3 == 10.0 { 100 } else { 0 };
    d_zero.len * 10 + d_nan.len * 1000 + flt.len + ok_t
};
"#;
    assert_4way("r3_verifier_round1_parity", src, Some("int:112"))
}
