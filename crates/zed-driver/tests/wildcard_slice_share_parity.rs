//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, zero compiler symbols, zero RC leaks) and negative
//! compile-diagnostic tests for:
//! - Wildcard `_ = e;`, partial tuple `a, _ = e;`, and bare-expression
//!   statement failure-atom propagation + top-level rejection.
//! - `O(log n)` `sliceByKey` across `PMap`, `PSet`, and ordered `PamSeq`
//!   (ascending, descending, open upper bound, and `key_fn` closure).
//! - `SharePlan` atomic RC specialization on `#parallel` scans and port escape.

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

fn assert_compile_rejected(tag: &str, src: &str, want_code: &str) -> TestRes {
    let res = compile_source(tag, src, CompileConfig::default());
    match res {
        Err(err) => {
            let msg = err.to_string();
            assert!(
                msg.contains(want_code),
                "expected `{want_code}` in compile error for `{tag}`, got: {msg}"
            );
        }
        Ok(compiled) => {
            assert!(
                compiled.has_errors(),
                "expected diagnostic error `{want_code}` for `{tag}`, got clean compile"
            );
            let codes: Vec<&str> = compiled
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.0)
                .collect();
            assert!(
                codes.iter().any(|c| c.contains(want_code)),
                "expected diagnostic `{want_code}` for `{tag}`, got: {codes:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn wildcard_and_bare_discard_failure_propagation_4way_parity() -> TestRes {
    let src = r#"
discard_wild() -> int | #divByZero = {
    _ = 1 div 0;
    7
};

discard_partial() -> int | #divByZero = {
    a, _ = (10, 1 div 0);
    a
};

discard_bare() -> int | #divByZero = {
    1 div 0;
    7
};

discard_ok() -> int | #divByZero = {
    _ = 10 div 2;
    7
};

discard_ltr() -> int | #divByZero | #outOfBounds = {
    _, _ = (1 div 0, [1][5]);
    0
};

main() -> int = {
    r1 = discard_wild() else #divByZero -> 42;
    r2 = discard_partial() else #divByZero -> 99;
    r3 = discard_bare() else #divByZero -> 55;
    r4 = discard_ok() else #divByZero -> 1;
    r5 = discard_ltr() else #divByZero -> 1000 else #outOfBounds -> 2000;
    r6 = ({ _ = 1 div 0; 3 }) else #divByZero -> 4;
    r1 + r2 + r3 + r4 + r5 + r6
};
"#;
    assert_4way("wildcard_discard_parity", src, Some("int:1207"))
}

#[test]
fn unhandled_wildcard_discards_rejected() -> TestRes {
    let top_level_wild = r#"
_ = 1 div 0;
main() -> int = 0;
"#;
    assert_compile_rejected("top_level_wild", top_level_wild, "E_UNHANDLED_FAILURE")?;

    let top_level_partial = r#"
a, _ = (1, 1 div 0);
main() -> int = a;
"#;
    assert_compile_rejected(
        "top_level_partial",
        top_level_partial,
        "E_UNHANDLED_FAILURE",
    )?;

    let unannotated_block = r#"
bad() -> int = {
    _ = 1 div 0;
    7
};
main() -> int = bad();
"#;
    assert_compile_rejected(
        "unannotated_block",
        unannotated_block,
        "E_UNHANDLED_FAILURE",
    )?;

    let unannotated_partial = r#"
bad() -> int = {
    a, _ = (1, 1 div 0);
    a
};
main() -> int = bad();
"#;
    assert_compile_rejected(
        "unannotated_partial",
        unannotated_partial,
        "E_UNHANDLED_FAILURE",
    )?;

    let unannotated_bare = r#"
bad() -> int = {
    1 div 0;
    7
};
main() -> int = bad();
"#;
    assert_compile_rejected("unannotated_bare", unannotated_bare, "E_UNHANDLED_FAILURE")?;

    let top_level_any_atom = r#"
f(x: int | #_) -> int | #_ = x;
_ = f(1);
main() -> int = 0;
"#;
    assert_compile_rejected("top_level_any_atom", top_level_any_atom, "E_TYPE_MISMATCH")?;

    let top_level_neg_ok = r#"
g() -> !int = "ok";
_ = g();
main() -> int = 1;
"#;
    assert_4way("top_level_neg_wildcard_ok", top_level_neg_ok, Some("int:1"))
}

#[test]
fn slice_by_key_pmap_pset_pam_and_keyfn_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    m = Map((10, 1), (20, 2), (30, 3), (40, 4), (50, 5));
    m_empty = m.sliceByKey(60, 70);
    m_sing = m.sliceByKey(30..=30);
    m_wide = m.sliceByKey(20, 40);
    m_excl = m.sliceByKey(20..<40);
    m_open = m.sliceByKey(40..);

    s = Set(10, 20, 30, 40, 50);
    s_empty = s.sliceByKey(60, 70);
    s_sing = s.sliceByKey(30..=30);
    s_wide = s.sliceByKey(20..=40);
    s_open = s.sliceByKey(40..);

    s_asc = Seq(50, 10, 40, 20, 30).sort();
    a_empty = s_asc.sliceByKey(60, 70);
    a_sing = s_asc.sliceByKey(30..=30);
    a_wide = s_asc.sliceByKey(20, 40);
    a_excl = s_asc.sliceByKey(20..<40);
    a_open = s_asc.sliceByKey(40..);

    s_desc = Seq(50, 10, 40, 20, 30).sortByDesc(x -> x);
    d_sing = s_desc.sliceByKey(30..=30);
    d_wide = s_desc.sliceByKey(20..=40);

    kf_seq = Seq(10, 15, 20, 25, 30).sortBy(x -> 100 - x);
    kf_sl = kf_seq.sliceByKey(x -> 100 - x, 75..=85);
    kf_sum = (kf_sl[0] + kf_sl[1] + kf_sl[2]) else #outOfBounds -> 0;

    m_v = m_sing[30] else #notFound -> 0;
    (m_empty.len * 100000
        + m_sing.len * 10000
        + m_wide.len * 1000
        + m_excl.len * 1000000
        + m_open.len * 100
        + s_empty.len * 100000
        + s_sing.len * 10
        + s_wide.len
        + s_open.len
        + a_empty.len * 100000
        + a_sing.len
        + a_wide.len
        + a_excl.len * 10000000
        + a_open.len
        + d_sing.len
        + d_wide.len
        + kf_sl.len
        + kf_sum
        + m_v)
};
"#;
    // m_excl(2)*1e6 + a_excl(2)*1e7 + m_sing(1)*1e4 + m_wide(3)*1e3 + m_open(2)*100
    // + s_sing(1)*10 + s_wide(3) + s_open(2) + a_sing(1) + a_wide(3) + a_open(2)
    // + d_sing(1) + d_wide(3) + kf_sl(3) + kf_sum(60) + m_v(3) = 22013291
    assert_4way("slice_by_key_parity", src, Some("int:22013291"))
}

#[test]
fn parallel_scan_and_shared_closure_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    xs: [int] = [1, 2, 3, 4, 5, 6, 7, 8];
    p_sum = xs.scan(0, (+), #parallel);
    p_mul = xs.scan(1, (*), #parallel);
    k = 10;
    f = (x: int) -> x + k;
    a = p_sum[7] else #outOfBounds -> 0;
    b = p_mul[3] else #outOfBounds -> 0;
    f(a) + b + xs.len
};
"#;
    // p_sum[7] = 36 -> f(36) = 46; p_mul[3] = 24; xs.len = 8 => 46 + 24 + 8 = 78
    assert_4way("parallel_scan_parity", src, Some("int:78"))
}

#[test]
fn single_operand_errs_set_preserved_4way_parity() -> TestRes {
    let handled = r#"
one_arith(a: int | #errs(Set(#e))) -> int = (a + 1) else #errs(_) -> 11;
one_coll(a: int | #errs(Set(#e))) -> int = ([10, 20][a]) else (#outOfBounds | #errs(_)) -> 12;
main() -> (int, int) = (one_arith(#errs({ #e })), one_coll(#errs({ #e })));
"#;
    assert_4way(
        "single_operand_errs_handled",
        handled,
        Some("tuple:(int:11,int:12)"),
    )?;

    let direct_arith = r#"
main() -> int | #errs(Set(#e)) = #errs({ #e }) + 1;
"#;
    let rep_arith = verify_differential(
        "single_operand_errs_direct_arith",
        direct_arith,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_arith.kernel_canonical, rep_arith.jit_pre_pe_canonical);
    assert_eq!(
        rep_arith.jit_pre_pe_canonical,
        rep_arith.jit_post_pe_canonical
    );
    assert_eq!(rep_arith.jit_post_pe_canonical, rep_arith.aot_canonical);
    assert!(
        rep_arith.aot_canonical.starts_with("atom:")
            && rep_arith.aot_canonical.contains("(set:{atom:"),
        "expected preserved #errs(Set(#e)) canonical form, got {}",
        rep_arith.aot_canonical
    );
    assert!(rep_arith.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let direct_coll = r#"
main() -> int | #outOfBounds | #errs(Set(#e)) = [10, 20][#errs({ #e })];
"#;
    let rep_coll = verify_differential(
        "single_operand_errs_direct_coll",
        direct_coll,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_coll.kernel_canonical, rep_coll.jit_pre_pe_canonical);
    assert_eq!(
        rep_coll.jit_pre_pe_canonical,
        rep_coll.jit_post_pe_canonical
    );
    assert_eq!(rep_coll.jit_post_pe_canonical, rep_coll.aot_canonical);
    assert_eq!(rep_coll.aot_canonical, rep_arith.aot_canonical);
    assert!(rep_coll.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let dup_collapse = r#"
dup_atoms(a: int | #e, b: int | #e) -> int = (a + b) else #e -> 42;
dup_errs(a: int | #errs(Set(#e)), b: int | #errs(Set(#e))) -> int =
    (a + b) else #e -> 77 else #errs(_) -> 99;
main() -> (int, int) = (dup_atoms(#e, #e), dup_errs(#errs({ #e }), #errs({ #e })));
"#;
    assert_4way(
        "duplicate_failure_atom_collapse",
        dup_collapse,
        Some("tuple:(int:42,int:77)"),
    )?;

    let diff_and_annotated_discards = r#"
p_diff(x: int | #_) -> int | #_ = {
    _ = x else #divByZero -> 0;
    7
};
p_diff_tup(x: int | #_) -> int | #_ = {
    a, _ = (3, x else #divByZero -> 0);
    a
};
p_annot_wild(x: int) -> int | #divByZero = {
    @custom _ = 1 div x;
    7
};
p_annot_expr(x: int) -> int | #divByZero = {
    @custom 1 div x;
    8
};
p_annot_tup(x: int) -> int | #divByZero = {
    @custom a, _ = (9, 1 div x);
    a
};
main() -> int = (
    (p_diff(#boom) else 10)
    + (p_diff(#divByZero) else 100)
    + (p_diff_tup(#boom) else 20)
    + (p_diff_tup(#divByZero) else 200)
    + (p_annot_wild(0) else #divByZero -> 30)
    + (p_annot_wild(1) else #divByZero -> 0)
    + (p_annot_expr(0) else #divByZero -> 40)
    + (p_annot_expr(1) else #divByZero -> 0)
    + (p_annot_tup(0) else #divByZero -> 50)
    + (p_annot_tup(1) else #divByZero -> 0)
);
"#;
    assert_4way(
        "diff_and_annotated_discard_4way_parity",
        diff_and_annotated_discards,
        Some("int:184"),
    )
}
