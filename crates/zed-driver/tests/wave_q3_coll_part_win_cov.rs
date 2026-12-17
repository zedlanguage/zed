//! Comprehensive coverage tests for Wave Q3 (`design/03-03 §3.4.1`) exercising
//! `Bytes`/`Map`/`Set`/`Range`/`List`/`Str` receivers, all 35 `CollPartWin` modes,
//! predicate narrowing forms (`!x is T`, `x == #a`, `x != #a`), empty/boundary inputs,
//! and static typecheck error paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{CompileConfig, OracleConfig, compile_source, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn q3_bytes_map_set_range_list_full_matrix_4way() -> TestRes {
    let src = r#"
main() -> int {
  // Normal for-comprehension (non-where-match push path)
  norm = for x in [1, 2, 3] { x + 1 };

  // Bytes: whereMap, partition, takeWhile, dropWhile, span, splitWhen, splitBy(elem/subseq/empty),
  //        isSorted, windows/chunks/chunksExact/pairs (normal + 0 + >len), distinct, dedup
  b = Bytes(1, 2, 2, 3, 2, 3, 4);
  bwm1 = b.whereMap(x -> if x > 1 { x + 10 } else { #none });
  bwm2 = b.whereMap((i, x) -> if i < 3 { x } else { #none });
  (bp1a, bp1b) = b.partition(x -> x >= 3);
  (bp2a, bp2b) = b.partition((i, x) -> i < 2 && x >= 1);
  btw1 = b.takeWhile(x -> x < 3);
  btw2 = b.takeWhile((i, x) -> i < 3 && x <= 2);
  bdw1 = b.dropWhile(x -> x < 3);
  bdw2 = b.dropWhile((i, x) -> i < 2 && x <= 2);
  (bsp1a, bsp1b) = b.span(x -> x < 3);
  (bsp2a, bsp2b) = b.span((i, x) -> i < 2 && x <= 2);
  bsw1 = b.splitWhen(x -> x == 3);
  bsw2 = b.splitWhen((i, x) -> i == 3 && x == 3);
  bsb_el = b.splitBy(2);
  bsb_sub = b.splitBy(Bytes(2, 3));
  bsb_emp = b.splitBy(Bytes());
  bis_t = if Bytes(1, 2, 2, 5).isSorted { 1 } else { 0 };
  bis_f = if Bytes(1, 3, 2).isSorted { 0 } else { 1 };
  bwin = b.windows(3);
  bwin_big = b.windows(99);
  bchk = b.chunks(3);
  (bce_full, bce_rem) = b.chunksExact(3);
  bpairs = b.pairs;
  bdist = b.distinct;
  bded = b.dedup;

  // List: splitBy(subseq/empty), windows(>len), chunksExact, Range.isSorted,
  //       isSortedBy (1-arg + 2-arg + false), distinctBy (1-arg + 2-arg),
  //       countsBy (1-arg + 2-arg), dedupBy
  xs = [1, 2, 3, 2, 3, 4];
  lsb_sub = xs.splitBy([2, 3]);
  lsb_emp = xs.splitBy([]);
  lwin_big = xs.windows(99);
  lchk = xs.chunks(2);
  r_sorted = if (1..=5).isSorted { 1 } else { 0 };
  isb1_f = if [3, 1, 2].isSortedBy(x -> x) { 0 } else { 1 };
  isb2_f = if [3, 1, 2].isSortedBy((i, x) -> x + i) { 0 } else { 1 };
  db1 = [1, 2, 3, 4].distinctBy(x -> x mod 2);
  cb1 = [1, 2, 3, 4].countsBy(x -> x mod 2);
  ded_b = [1, 1, 2].dedupBy((a, b) -> a == b);

  // Map & Set: whereMap, partition, partitionMap (1-arg + 2-arg + unit atom), frequencies, countsBy
  mp = { "a" -> 1, "b" -> 2, "c" -> 3 };
  mwm1 = mp.whereMap(v -> if v > 1 { v * 10 } else { #none });
  mwm2 = mp.whereMap((k, v) -> if k != "a" { v } else { #none });
  (mp1a, mp1b) = mp.partition(v -> v >= 2);
  (mp2a, mp2b) = mp.partition((k, v) -> k == "b" || v == 3);
  mfreq = mp.frequencies;
  mcb1 = mp.countsBy(v -> v mod 2);
  mcb2 = mp.countsBy((k, v) -> if k == "a" { 0 } else { v mod 2 });

  st = { 1, 2, 3, 4 };
  swm1 = st.whereMap(v -> if v > 2 { v * 10 } else { #none });
  (sp1a, sp1b) = st.partition(v -> v mod 2 == 0);

  // partitionMap with 2-arg callback AND bare unit atom tag (#skip | #ok(int))
  pm2 = [1, 2, 3].partitionMap((i, v) -> if i == 0 { #skip } else { #ok(v * 2) });

  // Predicate narrowing forms in partition: `!x is T`, `x == #a`, `x != #a`
  mix: [int | Utf8String] = [1, "a", 2, "b"];
  (not_int, is_int) = mix.partition(x -> !(x is int));
  tags: [#ok | #err] = [#ok, #err, #ok];
  (eq_ok, ne_ok) = tags.partition(t -> t == #ok);
  (ne_err, eq_err) = tags.partition(t -> t != #ok);

  norm.len
    + bwm1.len + bwm2.len + bp1a.len + bp1b.len + bp2a.len + bp2b.len
    + btw1.len + btw2.len + bdw1.len + bdw2.len + bsp1a.len + bsp1b.len
    + bsp2a.len + bsp2b.len + bsw1.len + bsw2.len
    + bsb_el.len + bsb_sub.len + bsb_emp.len + bis_t + bis_f
    + bwin.len + bwin_big.len + bchk.len + bce_full.len + bce_rem.len
    + bpairs.len + bdist.len + bded.len
    + lsb_sub.len + lsb_emp.len + lwin_big.len + lchk.len + r_sorted + isb1_f + isb2_f
    + db1.len + cb1.len + ded_b.len
    + mwm1.len + mwm2.len + mp1a.len + mp1b.len + mp2a.len + mp2b.len
    + mfreq.len + mcb1.len + mcb2.len + swm1.len + sp1a.len + sp1b.len
    + pm2.skip.len + pm2.ok.len
    + not_int.len + is_int.len + eq_ok.len + ne_ok.len + ne_err.len + eq_err.len
}
"#;
    let rep = verify_differential("q3_full_matrix.zed", src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    Ok(())
}

#[test]
fn q3_check_error_and_edge_branches() -> TestRes {
    let error_cases = [
        ("wm_bad_cb.zed", "main() -> Any { [1, 2].whereMap(42) }"),
        ("part_bad_cb.zed", "main() -> Any { [1, 2].partition(42) }"),
        (
            "part_non_bool.zed",
            "main() -> Any { [1, 2].partition(x -> x + 1) }",
        ),
        ("pm_bad_cb.zed", "main() -> Any { [1, 2].partitionMap(42) }"),
        (
            "pm_non_tagged.zed",
            "main() -> Any { [1, 2].partitionMap(x -> x + 1) }",
        ),
        ("tw_bad_cb.zed", "main() -> Any { [1, 2].takeWhile(42) }"),
        ("dw_bad_cb.zed", "main() -> Any { [1, 2].dropWhile(42) }"),
        ("span_bad_cb.zed", "main() -> Any { [1, 2].span(42) }"),
        ("sw_bad_cb.zed", "main() -> Any { [1, 2].splitWhen(42) }"),
        (
            "open_split_when.zed",
            "main() -> Any { (0..).splitWhen(x -> x == 2) }",
        ),
        ("open_split_by.zed", "main() -> Any { (0..).splitBy(2) }"),
        ("open_chunks.zed", "main() -> Any { (0..).chunks(2) }"),
        (
            "open_chunks_exact.zed",
            "main() -> Any { (0..).chunksExact(2) }",
        ),
        ("open_pairs.zed", "main() -> Any { (0..).pairs }"),
        (
            "open_is_sorted_by.zed",
            "main() -> Any { (0..).isSortedBy(x -> x) }",
        ),
        (
            "open_distinct_by.zed",
            "main() -> Any { (0..).distinctBy(x -> x) }",
        ),
        (
            "open_dedup_by.zed",
            "main() -> Any { (0..).dedupBy((a, b) -> a == b) }",
        ),
        (
            "open_counts_by.zed",
            "main() -> Any { (0..).countsBy(x -> x) }",
        ),
        ("db_bad_cb.zed", "main() -> Any { [1, 2].distinctBy(42) }"),
        ("dedby_bad_cb.zed", "main() -> Any { [1, 2].dedupBy(42) }"),
        ("cb_bad_cb.zed", "main() -> Any { [1, 2].countsBy(42) }"),
        ("isb_bad_cb.zed", "main() -> Any { [1, 2].isSortedBy(42) }"),
        ("subseq_non_seq.zed", "main() -> Any { (42).startsWith(1) }"),
        ("win_bad_arity.zed", "main() -> Any { [1, 2].windows() }"),
        ("dedby_bad_arity.zed", "main() -> Any { [1, 2].dedupBy() }"),
        ("db_bad_arity.zed", "main() -> Any { [1, 2].distinctBy() }"),
        ("cb_bad_arity.zed", "main() -> Any { [1, 2].countsBy() }"),
        (
            "part_non_coll.zed",
            "main() -> Any { (42).partition(x -> true) }",
        ),
    ];
    for (name, src) in error_cases {
        let out = compile_source(name, src, CompileConfig::default())?;
        assert!(out.has_errors(), "{name} should produce typecheck error");
    }

    // Also compile open-range takeWhile / dropWhile / span (valid!) and Bytes.span / Map.whereMap
    let ok_cases = [
        (
            "open_tw_dw_span.zed",
            "main() -> Any { a = (0..).takeWhile(x -> x < 5); b = (0..).dropWhile(x -> x < 5); c = (0..).span(x -> x < 5); (a, b, c) }",
        ),
        (
            "part_non_var_pred.zed",
            "f(x: int | Utf8String) -> bool { x is int }\nmain() -> Any { xs: [int | Utf8String] = [1, \"a\"]; xs.partition(f) }",
        ),
        (
            "part_other_var_is.zed",
            "main() -> Any { y: int | Utf8String = 1; xs: [int | Utf8String] = [1, \"a\"]; xs.partition(x -> y is int) }",
        ),
        (
            "part_other_eq.zed",
            "main() -> Any { xs: [int] = [1, 2]; xs.partition(x -> x == 1) }",
        ),
        (
            "part_atom_lhs.zed",
            "main() -> Any { xs: [#ok | #err] = [#ok, #err]; xs.partition(x -> #ok == x) }",
        ),
        (
            "pm_dup_tag.zed",
            "main() -> Any { xs: [int] = [1, 2]; xs.partitionMap(x -> if x > 1 { #a(1) } else { #a(\"s\") }) }",
        ),
        (
            "win_non_lit.zed",
            "f(n: int) -> Any { [1, 2, 3].windows(n) }",
        ),
        (
            "part_2arg_is.zed",
            "main() -> Any { xs: [int | Utf8String] = [1, \"a\"]; xs.partition((i, v) -> v is int) }",
        ),
        (
            "ord_sorted_by.zed",
            "main() -> bool { xs = [1, 2, 3].sort(); xs.isSortedBy(x -> x) }",
        ),
    ];
    for (name, src) in ok_cases {
        let out = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !out.has_errors(),
            "{name} should compile cleanly, got: {:?}",
            out.diagnostics
        );
    }
    Ok(())
}
