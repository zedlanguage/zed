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
    local a, _ = (10, 1 div 0);
    a
};

discard_bare() -> int | #divByZero = {
    _ = 1 div 0;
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
    local r1 = discard_wild() else #divByZero -> 42;
    local r2 = discard_partial() else #divByZero -> 99;
    local r3 = discard_bare() else #divByZero -> 55;
    local r4 = discard_ok() else #divByZero -> 1;
    local r5 = discard_ltr() else #divByZero -> 1000 else #outOfBounds -> 2000;
    local r6 = ({ _ = 1 div 0; 3 }) else #divByZero -> 4;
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
    local a, _ = (1, 1 div 0);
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

    let top_level_neg_rejected = r#"
g() -> !int = #boom;
_ = g();
main() -> int = 1;
"#;
    assert_compile_rejected(
        "top_level_neg_wildcard_rejected",
        top_level_neg_rejected,
        "E_TYPE_MISMATCH",
    )?;

    let top_level_neg_no_atoms_ok = r#"
g() -> !int & !#_ = "ok";
_ = g();
main() -> int = 1;
"#;
    assert_4way(
        "top_level_neg_no_atoms_wildcard_ok",
        top_level_neg_no_atoms_ok,
        Some("int:1"),
    )
}

#[test]
fn slice_by_key_pmap_pset_pam_and_keyfn_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local m = Map((10, 1), (20, 2), (30, 3), (40, 4), (50, 5));
    local m_empty = m.sliceByKey(60, 70);
    local m_sing = m.sliceByKey(30..=30);
    local m_wide = m.sliceByKey(20, 40);
    local m_excl = m.sliceByKey(20..<40);
    local m_open = m.sliceByKey(40..);

    local s = Set(10, 20, 30, 40, 50);
    local s_empty = s.sliceByKey(60, 70);
    local s_sing = s.sliceByKey(30..=30);
    local s_wide = s.sliceByKey(20..=40);
    local s_open = s.sliceByKey(40..);

    local s_asc = Seq(50, 10, 40, 20, 30).sort();
    local a_empty = s_asc.sliceByKey(60, 70);
    local a_sing = s_asc.sliceByKey(30..=30);
    local a_wide = s_asc.sliceByKey(20, 40);
    local a_excl = s_asc.sliceByKey(20..<40);
    local a_open = s_asc.sliceByKey(40..);

    local s_desc = Seq(50, 10, 40, 20, 30).sortByDesc(x -> x);
    local d_sing = s_desc.sliceByKey(30..=30);
    local d_wide = s_desc.sliceByKey(20..=40);

    local kf_seq = Seq(10, 15, 20, 25, 30).sortBy(x -> 100 - x);
    local kf_sl = kf_seq.sliceByKey(x -> 100 - x, 75..=85);
    local kf_sum = (kf_sl[0] + kf_sl[1] + kf_sl[2]) else #outOfBounds -> 0;

    local m_v = m_sing[30] else #notFound -> 0;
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
    local xs: [int] = [1, 2, 3, 4, 5, 6, 7, 8];
    local p_sum = xs.scan(0, (+), #parallel);
    local p_mul = xs.scan(1, (*), #parallel);
    local k = 10;
    local f = (x: int) -> x + k;
    local a = p_sum[7] else #outOfBounds -> 0;
    local b = p_mul[3] else #outOfBounds -> 0;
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
    local a, _ = (3, x else #divByZero -> 0);
    a
};
p_annot_wild(x: int) -> int | #divByZero = {
    @custom _ = 1 div x;
    7
};
p_annot_expr(x: int) -> int | #divByZero = {
    @log 1 div x;
    8
};
p_annot_tup(x: int) -> int | #divByZero = {
    @custom local a, _ = (9, 1 div x);
    a
};
main() -> int = (
    (p_diff(#boom) else _ -> 10)
    + (p_diff(#divByZero) else _ -> 100)
    + (p_diff_tup(#boom) else _ -> 20)
    + (p_diff_tup(#divByZero) else _ -> 200)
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

#[test]
fn r5_errs_soundness_non_atom_payload_and_range_summary_4way_parity() -> TestRes {
    // R5-01a & R5-01b negative controls: unsound `@checked -> int` functions must fail compilation.
    for (tag, bad_src, want_code) in [
        (
            "errs_union_sets_unsound",
            "f(a: int | #errs(Set(#e1) | Set(#e2)), b: int | #errs(Set(#e1) | Set(#e2))) -> int = (a + b) else #errs(_) -> 0;\n",
            "E_UNHANDLED_FAILURE",
        ),
        (
            "errs_any_unsound",
            "f(a: int | #errs(Any), b: int | #errs(Any)) -> int = (a + b) else #errs(_) -> 0;\n",
            "E_RETURN_TYPE_MISMATCH",
        ),
        (
            "range_summary_errs_singleton_unsound",
            "f(xs: [int | #errs(Set(#e))]) -> int = xs.rangeSummary(0, 2) else #errs(_) -> 0;\n",
            "E_UNHANDLED_FAILURE",
        ),
        (
            "range_summary_two_atoms_unsound",
            "f(xs: [int | #a | #b]) -> int = (xs.rangeSummary(0, 2) else #a -> 1) else #b -> 2;\n",
            "E_UNHANDLED_FAILURE",
        ),
    ] {
        let unit = zed_driver::compile_source(
            &format!("{tag}.zed"),
            bad_src,
            zed_driver::CompileConfig::default(),
        )?;
        assert!(
            unit.has_errors(),
            "{tag}: unsound program must be rejected at compile time"
        );
        let rendered = unit.render_diagnostics(zed_driver::DiagFormat::Plain);
        assert!(
            rendered.contains(want_code),
            "{tag}: expected {want_code}, got {rendered}"
        );
    }

    // R5-01b handled rangeSummary 4-way parity (1-elem preserved, 2-elem collapsed, 2 distinct wrapped, same atom).
    let range_handled = r#"
h_errs(xs: [int | #errs(Set(#e))]) -> int =
    (xs.rangeSummary(0, xs.len) else #errs(_) -> 12) else #e -> 11;
h_pair(xs: [int | #a | #b]) -> int =
    ((xs.rangeSummary(0, xs.len) else #a -> 1) else #b -> 2) else #errs(_) -> 3;
main() -> (int, int, int, int) = (
    h_errs([#errs({ #e })]),
    h_errs([#errs({ #e }), #errs({ #e })]),
    h_pair([#a, #b]),
    h_pair([#a, #a])
);
"#;
    assert_4way(
        "r5_range_summary_handled_4way",
        range_handled,
        Some("tuple:(int:12,int:11,int:3,int:1)"),
    )?;

    // R5-01c 4-way parity: map payload, empty set payload, and non-atom set payload NEVER flatten/unwrap.
    let map_pay = r#"
main() -> Any = #errs({ #e1 -> 99 }) + #errs({ #e1 -> 99 });
"#;
    let rep_map = verify_differential("r5_errs_map_payload", map_pay, &OracleConfig::default())?;
    assert!(
        rep_map.aot_canonical.contains("(map:{atom:")
            && rep_map.aot_canonical.contains("=>int:99})"),
        "expected preserved map payload, got {}",
        rep_map.aot_canonical
    );
    assert!(rep_map.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let empty_pay = r#"
main() -> #e1 | #errs(Set(int)) | #errs(Set(#e1 | #errs(Set(int)))) = { local s: Set(int) = {}; #errs(s) + #e1 };
"#;
    let rep_empty = verify_differential(
        "r5_errs_empty_set_payload",
        empty_pay,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        rep_empty.jit_pre_pe_canonical,
        rep_empty.jit_post_pe_canonical
    );
    assert_eq!(rep_empty.jit_post_pe_canonical, rep_empty.aot_canonical);
    assert!(
        rep_empty.aot_canonical.contains("(set:{") && rep_empty.aot_canonical.contains("(set:{})"),
        "expected `#errs({{ #errs({{}}), #e1 }})`, got {}",
        rep_empty.aot_canonical
    );

    let non_atom_set = r#"
f() -> int = (#errs({ 999 }) + #errs({ 999 })) else #errs(_) -> 77;
main() -> (int, Any) = (f(), #errs({ 999 }) + #errs({ 999 }));
"#;
    let rep_non_atom = verify_differential(
        "r5_errs_non_atom_set_never_unwraps",
        non_atom_set,
        &OracleConfig::default(),
    )?;
    assert!(
        rep_non_atom
            .aot_canonical
            .starts_with("tuple:(int:77,atom:")
            && rep_non_atom.aot_canonical.contains("(set:{int:999}))"),
        "expected wrapped `#errs({{ 999 }})`, never bare `int:999`, got {}",
        rep_non_atom.aot_canonical
    );

    // R5-01b oracle `#errs` canonical normalization under `-> Any` (previously skipped by exact_wire_tags).
    let any_errs = r#"
main() -> Any = #errs({ #e1 }) + #errs({ #e2 });
"#;
    let rep_any_errs = verify_differential(
        "r5_oracle_any_errs_set_norm",
        any_errs,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        rep_any_errs.kernel_canonical,
        rep_any_errs.jit_post_pe_canonical
    );
    assert_eq!(
        rep_any_errs.jit_post_pe_canonical,
        rep_any_errs.aot_canonical
    );
    assert!(rep_any_errs.aot_canonical.contains("(set:{atom:"));
    Ok(())
}

#[test]
fn r5_local_overload_and_manifest_prelude_4way_parity() -> TestRes {
    // R5-05a..e permanent 4-way differential parity across all local-overload & overload-value shapes.
    let local_all = r#"
top_f(a: int) -> int = a + 1;
top_f(a: bool) -> int = if a { 10 } else { 20 };
ap(cb: (int) -> int, x: int) -> int = cb(x);
take_cb(cb: (int) -> int) -> int = cb(4);
main() -> (int, int, int, int, int, int) = {
    local fwd = {
        local f(a: int) -> int = f(true) + a;
        local f(a: bool) -> int = if a { 7 } else { 0 };
        f(5) + f(false)
    };
    local cap_fwd = {
        local offset = 10;
        local f(a: int) -> int = f(true) + a;
        local f(a: bool) -> int = if a { offset } else { 0 };
        f(5)
    };
    local single_ufcs = {
        local inc(a: int) -> int = a + 1;
        local dbl(a: int) = a * 2;
        5.inc() + 3.dbl()
    };
    local rec_sib = {
        local f(b: bool) -> int = if b { 10 } else { 20 };
        local f(n: int) -> int = if n <= 0 { f(true) + f("k") } else { f(n - 1) + 1 };
        local f(s: Utf8String) -> int = s.len;
        f(3)
    };
    local def_cap = {
        local def_val = 40;
        local f(a: int, bonus: int = def_val) -> int = a + bonus;
        local f(a: bool) -> int = if a { 1 } else { 0 };
        local k = (x: int) -> f(x);
        k(2)
    };
    local val_pos = {
        local g_top = top_f;
        local h_top: (int) -> int = top_f;
        local loc_f(a: int) -> int = a * 3;
        local loc_f(a: bool) -> int = if a { 100 } else { 200 };
        local g_loc = loc_f;
        local h_loc: (int) -> int = loc_f;
        local cb(n: int) -> int = n + 100;
        g_top(1) + g_top(true) + h_top(2) + ap(top_f, 4)
            + g_loc(2) + g_loc(false) + h_loc(3) + ap(loc_f, 5)
            + take_cb(cb:)
    };
    (fwd, cap_fwd, single_ufcs, rec_sib, def_cap, val_pos)
};
"#;
    assert_4way(
        "r5_local_overload_all_shapes_4way",
        local_all,
        Some("tuple:(int:12,int:15,int:12,int:14,int:42,int:354)"),
    )?;

    // Round-2 audit reproducers (4-way parity): multi-cluster forward-capturing local fns,
    // intervening Stmt::Bind across zero-capture forward siblings, and full overload-alias
    // dispatch (labeled args, defaults, subsumed specificity, and Phase-2 atom bubbling).
    let r2_repros = r#"
spec_f(x: 0) -> 1 = 1;
spec_f(x: int) -> int = x + 1;
al_f(x: int, bonus: int = 10) -> int = x + bonus;
al_f(s: Utf8String) -> int = s.len;
union_f(x: int) -> int = x + 1;
union_f(s: Utf8String) -> int = s.len;
run_alias(n: int, v: int | #err) -> int = {
    local g1 = spec_f;
    local g2 = al_f;
    local g3: (int | Utf8String) -> int = union_f;
    local r_bub = g2(v) else #err -> 40;
    g1(n) + g1(0) + g2(x: 3) + g2(s: "hi") + g3(1) + g3("abc") + r_bub
};
main() -> (int, int, int, int, int) = {
    local cap_a = {
        local k = 10;
        local z(x: int) -> int = x + 1;
        local a(x: int) -> int = b(x) + k;
        local b(x: int) -> int = x + k;
        a(z(1))
    };
    local cap_b = {
        local k = 10;
        local c(x: int) -> int = x + k;
        local a(x: int) -> int = b(x) + k;
        local b(x: int) -> int = x + k;
        a(c(1))
    };
    local cap_c = {
        local k = 10;
        local z(x: int) -> int = x + 1;
        local m = z(k);
        local a(x: int) -> int = b(x) + m;
        local b(x: int) -> int = x + m;
        a(1)
    };
    local sep_zero = {
        local a(x: int) -> int = b(x) + 1;
        local y = 5;
        local b(x: int) -> int = x + 1;
        a(y)
    };
    (cap_a, cap_b, cap_c, sep_zero, run_alias(5, #err))
};
"#;
    assert_4way(
        "r5_r2_forward_capture_stmt_sep_and_alias_4way",
        r2_repros,
        Some("tuple:(int:22,int:31,int:23,int:7,int:67)"),
    )?;

    // Top-level overload aliases (unannotated `g = f`, chained `h = g`, annotated multi-arm
    // `g_ann`, single-arm first-class `g_one` passed to `ap`) + local narrowed annotated aliases
    // all compile cleanly and match 4-way with zero elaboration crashes.
    let r3_top_alias = r#"
f(x: int) -> int = x + 1;
f(s: Utf8String) -> int = s.len;
band_f(x: int) -> int = x;
band_f(x: int[1..=10]) -> Utf8String = "hi";
g = f;
h = g;
g_ann: (int | Utf8String) -> int = f;
g_one: int -> int = f;
ap(cb: int -> int) -> int = cb(10);
main() -> (int, int, Utf8String, int) = {
    local h_wide: int -> int | Utf8String = band_f;
    local h_mid: int[5..=15] -> int | Utf8String = band_f;
    local r_top = g(1) + h("abc") + g_ann(x: 2) + g_ann(s: "hi") + ap(g_one);
    (r_top, h_mid(12), h_wide(5), h_wide(100))
};
"#;
    assert_4way(
        "r5_r3_top_level_and_annotated_overload_aliases_4way",
        r3_top_alias,
        Some("tuple:(int:21,int:12,str:\"hi\",int:100)"),
    )?;

    // R5-04a end-to-end multi-unit workspace with manifest Tier-4 prelude exporting `Utf8String(Tag)`
    // alongside root ScopeId(0) built-in `Utf8String(Utf8String)`.
    let tmp = std::env::temp_dir().join(format!(
        "zed_r5_manifest_prelude_utf8_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("std"))?;
    std::fs::write(
        tmp.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    )?;
    std::fs::write(
        tmp.join("std/prel.zed"),
        "struct Tag { id: int }\nUtf8String(t: Tag) -> Utf8String = if t.id == 7 { \"tag#7\" } else { \"other\" };\n",
    )?;
    let main_path = tmp.join("main.zed");
    std::fs::write(
        &main_path,
        "fmt_both(s: Utf8String, t: Tag) -> Utf8String = \"${s}:${t}\";\nmain() -> Utf8String = fmt_both(\"ok\", Tag(id: 7));\n",
    )?;
    let ws = zed_driver::compile_workspace_file(&main_path, zed_driver::PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "manifest prelude Utf8String(Tag) must coexist with built-in Utf8String(Utf8String): {}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    assert_eq!(ws.unit_count(), 2);
    let compiled = ws.require_compiled()?;
    let jit = zed_driver::run_jit(compiled, &zed_driver::RunConfig::default(), None)?;
    assert_eq!(jit.canonical, "str:\"ok:tag#7\"");
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn local_alias_pun_errs_and_annotated_local_fn_4way_parity() -> TestRes {
    // Identity-map `#errs` family unwraps to bare `#e` across all 4 backends, while
    // non-identity map `{ #e -> 99 }` stays wrapped as `#errs(...)`.
    let errs_self_map = r#"
main() -> (int, int, Any) = (
    ((#errs({ #e -> #e }) + #errs({ #e -> #e })) else #e -> 77) else #errs(_) -> 5,
    ((#errs({ #e -> 99 }) + #errs({ #e -> 99 })) else #e -> 77) else #errs(_) -> 5,
    #errs({ #e -> #e }) + #errs({ #e -> #e }),
);
"#;
    let rep_map = verify_differential(
        "errs_self_map_4way_parity",
        errs_self_map,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_map.kernel_canonical, rep_map.jit_pre_pe_canonical);
    assert_eq!(rep_map.jit_pre_pe_canonical, rep_map.jit_post_pe_canonical);
    assert_eq!(rep_map.jit_post_pe_canonical, rep_map.aot_canonical);
    assert!(
        rep_map
            .aot_canonical
            .starts_with("tuple:(int:77,int:5,atom:")
            && !rep_map.aot_canonical.contains("(map:"),
        "expected bare `#e` third tuple slot, got {}",
        rep_map.aot_canonical
    );
    assert!(rep_map.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Forward capturing local functions across `Stmt::Bind`, local `Utf8String`
    // default-parameter interpolation inside a lambda, annotated overload alias
    // atom bubbling, forward-called `@inline local f`, and punned overload/alias
    // arguments & checked record literals — all 4-way differential parity.
    let combined = r#"
struct Wrap { g: (int) -> int }
struct Tag { id: int }
f(x: 0) -> int = 100;
f(x: int | #err) -> int = 1;
f(s: Utf8String) -> int = s.len;
f_pun(x: int) -> int = x + 1;
f_pun(s: Utf8String) -> int = s.len;
g = f_pun;
take(g: (int) -> int) -> int = g(10);
take_cb(cb: (int) -> int) -> int = cb(5);
run_alias(c: bool) -> (int, int, int, int) = {
    local g_ann: (int | Utf8String) -> int = f;
    local g_allow: (int | #err | Utf8String) -> int = f;
    (
        g_ann(x: #err) else #err -> 77,
        g_ann(if c { 0 } else { #err }) else #err -> 77,
        g_ann(if !c { 0 } else { #err }) else #err -> 77,
        g_allow(#err),
    )
};
main() -> (int, int, Utf8String, (int, int, int, int), int, int) = {
    local fwd_bind = {
        local k = 4;
        local a(n: int) -> int = b(n);
        local z = 3;
        local b(n: int) -> int = k + n;
        a(z)
    };
    local fwd_later_cap = {
        local a(n: int) -> int = b(n);
        local z = 10;
        local b(n: int) -> int = z + n;
        a(5)
    };
    local interp_def = {
        local want_id = 7;
        local suffix_v = "tag7!";
        local Utf8String(t: Tag, suf: Utf8String = suffix_v) -> Utf8String =
            if t.id == want_id { suf } else { "other" };
        local mk = (t: Tag) -> "v=${t}";
        mk(Tag(id: 7))
    };
    local annot_fwd = {
        local call_both() -> int = af(2) + af("abc");
        @inline local af(x: int) -> int = x * 10;
        @inline local af(s: Utf8String) -> int = s.len;
        call_both()
    };
    local pun_all = {
        local w = Wrap(g:);
        local r: { g: (int) -> int } = { g: };
        local k = 20;
        local cb(x: int) -> int = x + k;
        local cb(s: Utf8String) -> int = s.len;
        local lam = () -> take_cb(cb:);
        take(g:) + (w.g)(0) + (r.g)(3) + lam()
    };
    (fwd_bind, fwd_later_cap, interp_def, run_alias(true), annot_fwd, pun_all)
};
"#;
    assert_4way(
        "local_alias_pun_and_annotated_local_fn_4way",
        combined,
        Some(
            "tuple:(int:7,int:15,str:\"v=tag7!\",tuple:(int:77,int:100,int:77,int:1),int:23,int:41)",
        ),
    )?;

    // Compile-rejection checks for recursive Mu `#errs`, self-map `#errs`,
    // annotated alias disallowed `#err`, and ambiguous punned overload value.
    assert_compile_rejected(
        "reject_mu_errs_unhandled",
        "type P = Set(#e) | #more(P);\nf(a: int | #errs(P), b: int | #errs(P)) -> int = (a + b) else #errs(_) -> 0;\n",
        "E_UNHANDLED_FAILURE",
    )?;
    assert_compile_rejected(
        "reject_self_map_errs_unhandled",
        "f() -> int = (#errs({ #e -> #e }) + #errs({ #e -> #e })) else #errs(_) -> 0;\n",
        "E_UNHANDLED_FAILURE",
    )?;
    assert_compile_rejected(
        "reject_annotated_alias_disallowed_atom",
        "f(x: int | #err) -> int = 1;\nf(s: Utf8String) -> int = s.len;\nmain() -> int = { local g: (int | Utf8String) -> int = f; g(#err) };\n",
        "E_UNHANDLED_FAILURE",
    )?;
    assert_compile_rejected(
        "reject_ambiguous_pun_overload_value",
        "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\ntake_any(g: Any) -> int = 0;\nmain() -> int = { local g = f; take_any(g:) };\n",
        "E_AMBIGUOUS_CALL",
    )?;
    Ok(())
}
