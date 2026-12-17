//! End-to-end 4-way differential parity, `for ... where match` (implicit & explicit
//! scrutinees), `.filter` deprecation warning + fix-it, complement type narrowing,
//! formatter round-trip, `OrderTable` folding, and stripped `< 1 MB` AOT ELF audit
//! for Wave Q3 (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_module, format_source_canonical, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_four_way_parity(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT != AOT ELF"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: canonical mismatch");
    assert!(rep.max_check_executions <= 1, "{tag}: check ran > 1 time");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn q3_for_where_match_format_roundtrip_and_multi_gen_error() -> TestRes {
    let src = "\
main() -> ([int], [int]) {
  xs = [#ok(1), #err(2), #ok(5)];
  a = for e in xs where match { #ok(x) where x > 2 -> x * 10 };
  b = for x in [1, 2], y in [3, 4] where match (x, y) { (1, v) -> v * 2 };
  (a, b)
}
";
    let mut it1 = Interner::new();
    let p1 = parse_module(FileId(0), src, &mut it1);
    assert!(p1.errors.is_empty(), "parse1 failed: {:?}", p1.errors);
    let fmt_compact = format_module(&p1.arena, &it1, &p1.top_decls);
    assert!(
        fmt_compact.contains("where match {"),
        "expected implicit `where match {{` in formatted output:\n{fmt_compact}"
    );
    assert!(
        fmt_compact.contains("where match (x, y) {"),
        "expected explicit `where match (x, y) {{` in formatted output:\n{fmt_compact}"
    );
    let canon1 = format_source_canonical(FileId(0), src)?.formatted;
    let canon2 = format_source_canonical(FileId(0), &canon1)?.formatted;
    assert_eq!(canon1, canon2, "canonical formatter not idempotent");

    let mut it2 = Interner::new();
    let p2 = parse_module(FileId(0), &canon1, &mut it2);
    assert!(p2.errors.is_empty(), "parse2 failed: {:?}", p2.errors);

    // Multi-generator `for ... where match` without an explicit scrutinee must emit a parse error.
    let bad_multi = "main() -> [int] { for a in [1], b in [2] where match { (x, y) -> x + y } }\n";
    let mut it3 = Interner::new();
    let p3 = parse_module(FileId(0), bad_multi, &mut it3);
    assert!(
        !p3.errors.is_empty(),
        "multi-generator implicit `where match` must fail parsing"
    );
    Ok(())
}

#[test]
fn q3_for_where_match_implicit_explicit_and_none_4way() -> TestRes {
    assert_four_way_parity(
        "for_where_match_implicit_and_none",
        r#"
main() -> ([int], [int | #none]) {
  xs = [#ok(1), #err("bad"), #ok(4), #ok(9)];
  a = for e in xs where match { #ok(v) where v > 2 -> v * 10 };
  b = for e in xs where match { #ok(v) where v == 1 -> #none, #ok(v) -> v };
  (a, b)
}
"#,
        "tuple:(array:[int:40,int:90],array:[atom:23,int:4,int:9])",
    )?;

    assert_four_way_parity(
        "for_where_match_explicit_and_multigen",
        r#"
main() -> ([int], [int]) {
  events = [{ kind: #click(7) }, { kind: #noop }, { kind: #click(3) }];
  clicks = for e in events where match e.kind { #click(x) -> x };
  pairs = for a in [#some(2), #none], b in [#some(10), #some(20)] where match (a, b) {
    (#some(x), #some(y)) -> x + y
  };
  (clicks, pairs)
}
"#,
        "tuple:(array:[int:7,int:3],array:[int:12,int:22])",
    )
}

#[test]
fn q3_where_map_partition_and_partition_map_4way() -> TestRes {
    assert_four_way_parity(
        "where_map_1arg_and_2arg",
        r#"
main() -> ([int], [int]) {
  xs = [1, 2, 3, 4];
  a = xs.whereMap(v -> if v mod 2 == 0 { v * 10 } else { #none });
  b = xs.whereMap((i, v) -> if i >= 2 { i + v } else { #none });
  (a, b)
}
"#,
        "tuple:(array:[int:20,int:40],array:[int:5,int:7])",
    )?;

    assert_four_way_parity(
        "partition_complement_narrowing",
        r#"
main() -> (int, int, int, int) {
  xs: [int | Utf8String] = [1, "aa", 3, "bbb", 5];
  (nums, strs) = xs.partition(v -> v is int);
  (not_nums, yes_nums) = xs.partition(v -> !(v is int));
  s1 = loop i { initial .acc = 0; while i < nums.len; acc' = acc + (nums[i] else #outOfBounds -> 0); }.acc;
  s2 = loop i { initial .acc = 0; while i < strs.len; acc' = acc + (strs[i] else #outOfBounds -> "").len; }.acc;
  s3 = loop i { initial .acc = 0; while i < not_nums.len; acc' = acc + (not_nums[i] else #outOfBounds -> "").len; }.acc;
  s4 = loop i { initial .acc = 0; while i < yes_nums.len; acc' = acc + (yes_nums[i] else #outOfBounds -> 0); }.acc;
  (s1, s2, s3, s4)
}
"#,
        "tuple:(int:9,int:5,int:5,int:9)",
    )?;

    assert_four_way_parity(
        "partition_map_closed_union",
        r#"
main() -> ([int], [Utf8String]) {
  xs = [1, 2, 3, 4];
  r = xs.partitionMap(v -> if v mod 2 == 0 { #even(v * 2) } else { #odd("x") });
  (r.even, r.odd)
}
"#,
        "tuple:(array:[int:4,int:8],array:[str:\"x\",str:\"x\"])",
    )
}

#[test]
fn q3_filter_deprecation_warning_fixit_and_where_parity_4way() -> TestRes {
    let deprecated_src = "run(xs: [int]) -> int { xs.filter(v -> v > 2).len }\nmain() -> int { run([1, 2, 3, 4]) }\n";
    let unit = compile_source("dep_filter.zed", deprecated_src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "deprecated `.filter` must remain operational"
    );
    let dep = unit
        .staged
        .typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == "W_DEPRECATED_FILTER")
        .ok_or("expected W_DEPRECATED_FILTER warning")?;
    let repair = dep
        .repairs
        .first()
        .ok_or("expected machine-applicable repair on W_DEPRECATED_FILTER")?;
    let edit = repair.edits.first().ok_or("expected single TextEdit")?;
    assert_eq!(edit.replacement, "where");
    let lo = edit.span.start.as_usize();
    let hi = edit.span.end.as_usize();
    assert_eq!(&deprecated_src[lo..hi], "filter");
    let fixed = format!(
        "{}{}{}",
        &deprecated_src[..lo],
        edit.replacement,
        &deprecated_src[hi..]
    );
    let fixed_unit = compile_source("fixed_where.zed", &fixed, CompileConfig::default())?;
    assert!(
        fixed_unit.staged.typed.diags.is_empty(),
        "fixed `.where` must emit zero warnings: {:?}",
        fixed_unit.staged.typed.diags
    );

    assert_four_way_parity(
        "where_narrowing_only",
        r#"
count_where(mixed: [int | Utf8String]) -> int {
  mixed.where(v -> v is int).len
}
main() -> int {
  count_where([5, "a", 2, "b", 8])
}
"#,
        "int:3",
    )?;
    assert_four_way_parity(
        "filter_narrowing_only",
        r#"
count_filter(mixed: [int | Utf8String]) -> int {
  mixed.filter(v -> v is int).len
}
main() -> int {
  count_filter([5, "a", 2, "b", 8])
}
"#,
        "int:3",
    )?;
    assert_four_way_parity(
        "sorted_where_filter_order",
        r#"
main() -> (bool, bool) {
  sorted = [9, 1, 5, 3, 7].sort();
  (sorted.where(v -> v > 2).isSorted, sorted.filter(v -> v > 2).isSorted)
}
"#,
        "tuple:(bool:true,bool:true)",
    )
}

#[test]
fn q3_prefix_suffix_split_subseq_sorted_windows_dedup_4way() -> TestRes {
    assert_four_way_parity(
        "while_span_lazy_open_range",
        r#"
main() -> ([int], [int], ([int], [int]), [int]) {
  xs = [1, 2, 3, 1, 2];
  tw = xs.takeWhile(v -> v < 3);
  dw = xs.dropWhile(v -> v < 3);
  sp = xs.span(v -> v < 3);
  lazy_tw = (0..).takeWhile(v -> v < 5);
  (tw, dw, sp, lazy_tw)
}
"#,
        "tuple:(array:[int:1,int:2],array:[int:3,int:1,int:2],tuple:(array:[int:1,int:2],array:[int:3,int:1,int:2]),array:[int:0,int:1,int:2,int:3,int:4])",
    )?;

    assert_four_way_parity(
        "split_and_subseq_all_carriers",
        r#"
main() -> ([[int]], [[int]], bool, bool, bool, int | #none, int | #none, bool) {
  xs = [1, 0, 2, 3, 0, 4];
  sw = xs.splitWhen(v -> v == 0);
  sb = xs.splitBy(0);
  s1 = [1, 2, 3, 4].startsWith([1, 2]);
  e1 = [1, 2, 3, 4].endsWith([3, 4]);
  c1 = [1, 2, 3, 4].containsSubseq([2, 3]);
  i1 = [1, 2, 1, 2, 3].indexOfSubseq([1, 2, 3]);
  i2 = "aaaaab".indexOfSubseq("aaab");
  b1 = Bytes(1, 2, 3, 4).containsSubseq(Bytes(2, 3));
  (sw, sb, s1, e1, c1, i1, i2, b1)
}
"#,
        "tuple:(array:[array:[int:1],array:[int:2,int:3],array:[int:4]],array:[array:[int:1],array:[int:2,int:3],array:[int:4]],bool:true,bool:true,bool:true,int:2,int:2,bool:true)",
    )?;

    assert_four_way_parity(
        "is_sorted_windows_dedup_frequencies",
        r#"
main() -> (bool, bool, [[int]], ([[int]], [int]), [(int, int)], [int], [int], int) {
  a = [1, 2, 2, 3].isSorted;
  b = [3, 1, 2].isSorted;
  w = [1, 2, 3, 4].windows(2);
  ce = [1, 2, 3, 4, 5].chunksExact(2);
  ps = [10, 20, 30].pairs;
  ds = [3, 1, 3, 2, 1].distinct;
  dd = [1, 1, 2, 2, 2, 1].dedup;
  fr = [1, 2, 1, 3, 1].frequencies;
  (a, b, w, ce, ps, ds, dd, fr.len)
}
"#,
        "tuple:(bool:true,bool:false,array:[array:[int:1,int:2],array:[int:2,int:3],array:[int:3,int:4]],tuple:(array:[array:[int:1,int:2],array:[int:3,int:4]],array:[int:5]),array:[tuple:(int:10,int:20),tuple:(int:20,int:30)],array:[int:3,int:1,int:2],array:[int:1,int:2,int:1],int:3)",
    )
}

#[test]
fn q3_static_error_diagnostics() -> TestRes {
    let bad_pred = compile_source(
        "bad_pred.zed",
        "main() -> ([int], [int]) { [1, 2].partition(x -> x + 1) }",
        CompileConfig::default(),
    )?;
    assert!(
        bad_pred.has_errors(),
        "non-bool partition predicate must fail typecheck"
    );

    let bad_pmap = compile_source(
        "bad_pmap.zed",
        "main() -> any { [1, 2].partitionMap(x -> x + 1) }",
        CompileConfig::default(),
    )?;
    assert!(
        bad_pmap.has_errors(),
        "non-atom-union partitionMap return must fail typecheck"
    );

    let bad_win = compile_source(
        "bad_win.zed",
        "main() -> any { [1, 2, 3].windows(\"two\") }",
        CompileConfig::default(),
    )?;
    assert!(
        bad_win.has_errors(),
        "non-int windows size must fail typecheck"
    );

    let removed_collect = compile_source(
        "removed_collect.zed",
        "main() -> any { [1, 2].collect { x -> x } }",
        CompileConfig::default(),
    )?;
    assert!(
        removed_collect.has_errors(),
        "removed `.collect {{ ... }}` must be rejected"
    );
    Ok(())
}

#[test]
fn q3_bytes_str_subseq_and_two_arg_callbacks_4way() -> TestRes {
    let src = r#"
main() -> int {
  b = Bytes(1, 2, 3, 4, 2, 3);
  bsw = if b.startsWith(Bytes(1, 2)) { 1 } else { 0 };
  bew = if b.endsWith(Bytes(2, 3)) { 1 } else { 0 };
  bcs = if b.containsSubseq(Bytes(3, 4)) { 1 } else { 0 };
  bix = match b.indexOfSubseq(Bytes(2, 3)) { #none -> -1, k -> k };
  bmiss = match b.indexOfSubseq(Bytes(9, 9)) { #none -> 1, _ -> 0 };
  bempty = match b.indexOfSubseq(Bytes()) { #none -> -1, k -> k };
  blong = if Bytes(1).startsWith(Bytes(1, 2)) { 0 } else { 1 };

  s = "abracadabra";
  ssw = if s.startsWith("abra") { 1 } else { 0 };
  sew = if s.endsWith("dabra") { 1 } else { 0 };
  scs = if s.containsSubseq("cada") { 1 } else { 0 };
  six = match s.indexOfSubseq("cada") { #none -> -1, k -> k };
  smiss = match s.indexOfSubseq("xyz") { #none -> 1, _ -> 0 };
  sempty = match s.indexOfSubseq("") { #none -> -1, k -> k };

  xs = [10, 20, 30, 40];
  wm2 = xs.whereMap((k, v) -> if k mod 2 == 0 { v + k } else { #none });
  (p2a, p2b) = xs.partition((k, v) -> k < 2 && v >= 10);
  tw2 = xs.takeWhile((k, v) -> k < 2 && v < 30);
  dw2 = xs.dropWhile((k, v) -> k < 2 && v < 30);
  (sp2a, sp2b) = xs.span((k, v) -> k < 2 && v < 30);
  sw2 = xs.splitWhen((k, v) -> k == 1 && v == 20);
  is2 = if xs.isSortedBy((k, v) -> v + k) { 1 } else { 0 };
  db2 = [1, 1, 2, 2].distinctBy((k, v) -> v + (k mod 1));
  cb2 = [1, 2, 1].countsBy((k, v) -> v + (k mod 1));

  empty: [int] = [];
  ewin = empty.windows(2).len;
  echk = empty.chunks(2).len;
  (ecex0, ecex1) = empty.chunksExact(2);
  epair = empty.pairs.len;
  edist = empty.distinct.len;
  eded = empty.dedup.len;
  efreq = empty.frequencies.len;
  esb = empty.splitBy(0).len;
  single_ded = [7].dedup.len;
  all_eq_ded = [7, 7, 7].dedup.len;
  ded_by = [10, 12, 21, 23].dedupBy((a, b) -> (a / 10) == (b / 10)).len;

  bsw + bew + bcs + bix + bmiss + bempty + blong
    + ssw + sew + scs + six + smiss + sempty
    + wm2.len + p2a.len + p2b.len + tw2.len + dw2.len
    + sp2a.len + sp2b.len + sw2.len + is2 + db2.len + cb2.len
    + ewin + echk + ecex0.len + ecex1.len + epair + edist + eded + efreq + esb
    + single_ded + all_eq_ded + ded_by
}
"#;
    assert_four_way_parity("q3_bytes_str_2arg.zed", src, "int:40")?;
    Ok(())
}

#[test]
fn q3_where_match_multiline_fmt_and_extra_diags() -> TestRes {
    let long_src = "run(xs: [#ok(int) | #err(int) | #skip]) -> [int] {\n  for e in xs where match e {\n    #ok(value) where value > 100 -> value * 2 + 1,\n    #err(code) where code < 0 -> 0 - code,\n  }\n}\n";
    let fmt1 = format_source_canonical(FileId(0), long_src)?;
    let fmt2 = format_source_canonical(FileId(1), &fmt1.formatted)?;
    assert_eq!(fmt1.formatted, fmt2.formatted);

    let bad_cases = [
        (
            "bad_tw.zed",
            "main() -> any { [1, 2].takeWhile(x -> x + 1) }",
        ),
        (
            "bad_dw.zed",
            "main() -> any { [1, 2].dropWhile(x -> x + 1) }",
        ),
        ("bad_span.zed", "main() -> any { [1, 2].span(x -> x + 1) }"),
        (
            "bad_sw.zed",
            "main() -> any { [1, 2].splitWhen(x -> x + 1) }",
        ),
        ("bad_chk.zed", "main() -> any { [1, 2].chunks(\"x\") }"),
        ("bad_ce.zed", "main() -> any { [1, 2].chunksExact(\"x\") }"),
        (
            "bad_dedby.zed",
            "main() -> any { [1, 2].dedupBy((a, b) -> a + b) }",
        ),
        ("bad_open_dist.zed", "main() -> any { (0..).distinct }"),
        ("bad_open_ded.zed", "main() -> any { (0..).dedup }"),
        ("bad_open_freq.zed", "main() -> any { (0..).frequencies }"),
        ("bad_open_win.zed", "main() -> any { (0..).windows(2) }"),
    ];
    for (name, src) in bad_cases {
        let u = compile_source(name, src, CompileConfig::default())?;
        assert!(u.has_errors(), "{name} must fail typecheck");
    }
    Ok(())
}
