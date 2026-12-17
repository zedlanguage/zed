//! Comprehensive audit, `>= 95.00%` coverage closure, and Core-0 Hardware-PMU scaling suite
//! for Collection Query/Filter/Quantifier/PartWin/ReadFacet checking & elaboration (`TODO.md` §9).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn check_and_elab(src: &str, expect_ok: bool) -> (Vec<String>, Vec<String>) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    let _ = interner.intern("none");
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let errs: Vec<String> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.to_string())
        .collect();
    let warns: Vec<String> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .map(|d| d.code.to_string())
        .collect();
    if expect_ok {
        assert!(
            errs.is_empty(),
            "expected 0 errors, got {errs:?}\nsrc:\n{src}"
        );
        let zir = lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        assert!(zir.is_ok(), "ZIR elab failed: {:?}\nsrc:\n{src}", zir.err());
        let kern = lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        assert!(
            kern.is_ok(),
            "Kernel elab failed: {:?}\nsrc:\n{src}",
            kern.err()
        );
    }
    (errs, warns)
}

#[test]
fn part_win_where_map_partition_and_for_where_match_full_elab() {
    let src = r#"
use_where_map(xs: [int], m: Map(int, int)) -> ([int], Map(int, int)) = (
    xs.whereMap(x -> if x > 0 { x * 2 } else { #none }),
    m.whereMap((k, v) -> if k > 0 { v + 1 } else { #none }),
);

use_partition(xs: [int | Utf8String], atoms: [#a | #b | #c], b: Bytes, m: Map(int, int)) = (
    xs.partition(v -> v is int),
    xs.partition(v -> (v is int)),
    xs.partition(v -> !(v is int)),
    xs.partition(v -> v is not int),
    atoms.partition(a -> a == #a),
    atoms.partition(a -> a != #a),
    atoms.partition(a -> #b == a),
    b.partition(x -> x > 0),
    m.partition((k, v) -> k < v),
);

use_partition_map(xs: [int], m: Map(int, int)) = (
    xs.partitionMap(x -> if x < 0 { #neg(x) } else if x == 0 { #zero } else { #pos(x) }),
    xs.partitionMap(x -> if x < 0 { #a(x) } else { #a(x + 1) }),
    m.partitionMap((k, v) -> if k == 0 { #z(v) } else { #nz(v) }),
);

use_for_where_match(xs: [#ok(int) | #err(Utf8String)]) -> ([int], [int]) = (
    for x in xs where match { #ok(n) -> n },
    for x in xs where match x { #ok(n) -> n + 1 },
);
"#;
    check_and_elab(src, true);
}

#[test]
fn part_win_seq_dedup_windows_chunks_subseq_and_counts_full_elab() {
    let src = r#"
seq_ops(xs: [int], b: Bytes) = (
    xs.takeWhile(x -> x > 0),
    xs.takeWhile((i, x) -> i < x),
    xs.dropWhile(x -> x < 10),
    xs.dropWhile((i, x) -> i < x),
    xs.span(x -> x != 0),
    xs.span((i, x) -> i != x),
    xs.splitBy([1, 2]),
    for x in xs { x + 1 },
    b.takeWhile(x -> x > 0),
    b.dropWhile(x -> x > 0),
    b.span(x -> x > 0),
    xs.splitWhen(x -> x == 0),
    xs.splitWhen((i, x) -> i == x),
    b.splitWhen(x -> x == 0),
    xs.splitBy(0),
    b.splitBy(0),
);

subseq_and_sorted(xs: [int], b: Bytes) = (
    xs.startsWith([1, 2]),
    xs.endsWith([3]),
    xs.containsSubseq([1]),
    xs.indexOfSubseq([1]) else #none -> -1,
    xs.startsWith([]),
    xs.endsWith([]),
    xs.containsSubseq([]),
    b.startsWith(b),
    b.endsWith(b),
    b.containsSubseq(b),
    b.indexOfSubseq(b) else #none -> -1,
    xs.isSorted,
    xs.isSorted(),
    b.isSorted,
    xs.isSortedBy(x -> x),
    xs.isSortedBy((i, x) -> i + x),
    "hello".startsWith("he"),
    "hello".endsWith("lo"),
    "hello".containsSubseq("ll"),
    "hello".indexOfSubseq("ll") else #none -> -1,
    [1, 2, 3].indexOfSubseq([2]) else #none -> -1,
    xs.sort().isSorted,
    xs.sort().isSortedBy(x -> x),
);

win_dedup_counts(xs: [int], b: Bytes, k: int) = (
    xs.windows(2),
    xs.chunks(3),
    xs.chunksExact(2),
    xs.windows(k),
    xs.chunks(k),
    xs.chunksExact(k),
    b.windows(2),
    b.chunks(2),
    b.chunksExact(2),
    xs.pairs,
    xs.pairs(),
    xs.distinct,
    xs.distinct(),
    b.distinct,
    xs.distinctBy(x -> x),
    xs.distinctBy((i, x) -> i + x),
    xs.dedup,
    xs.dedup(),
    b.dedup,
    xs.dedupBy((a, c) -> a == c),
    xs.frequencies,
    xs.frequencies(),
    xs.countsBy(x -> x),
    xs.countsBy((i, x) -> i + x),
);
"#;
    check_and_elab(src, true);
}

#[test]
fn part_win_error_paths_and_filter_deprecation() {
    let bad_cases = [
        "f(xs: [int]) = xs.whereMap();",
        "f(xs: [int]) = xs.partition();",
        "f(xs: [int]) = xs.partition(x -> x + 1);",
        "f(xs: [int]) = xs.partitionMap();",
        "f(xs: [int]) = xs.partitionMap(x -> x + 1);",
        "f(xs: [int]) = xs.takeWhile();",
        "f(xs: [int]) = xs.takeWhile(x -> x);",
        "f(xs: [int]) = xs.splitWhen();",
        "f(xs: [int]) = xs.splitWhen(x -> x);",
        "f(xs: [int]) = xs.splitBy();",
        "f(xs: [int]) = xs.startsWith();",
        "f(xs: [int]) = xs.startsWith(123);",
        "f(b: Bytes) = b.startsWith([1]);",
        "f(xs: [int]) = xs.isSortedBy();",
        "f(xs: [int]) = xs.windows();",
        "f(xs: [int]) = xs.windows(\"bad\");",
        "f(xs: [int]) = xs.distinctBy();",
        "f(xs: [int]) = xs.dedupBy();",
        "f(xs: [int]) = xs.dedupBy((a, b) -> a + b);",
        "f(xs: [int]) = xs.countsBy();",
    ];
    for src in bad_cases {
        let (errs, _) = check_and_elab(src, false);
        assert!(!errs.is_empty(), "expected error for `{src}`");
    }

    let (_, warns_filt) = check_and_elab("f(xs: [int]) = xs.filter(x -> x > 0);", true);
    assert!(
        warns_filt.iter().any(|w| w == "W_DEPRECATED_FILTER"),
        "expected W_DEPRECATED_FILTER, got {warns_filt:?}"
    );
    let (_, warns_where) = check_and_elab("f(xs: [int]) = xs.where(x -> x > 0);", true);
    assert!(
        warns_where.is_empty(),
        "unexpected warnings: {warns_where:?}"
    );
}

#[test]
fn read_facets_coll_seq_facets_peek_and_lower_expr_coll_closure() {
    let src = r#"
read_facets(s: Utf8String) = (
    s::chars,
    s::nfc,
    s::nfd,
    s::nfkc,
    s::nfkd,
    s::u8,
    s::codepoints,
    s.lower,
    s.upper,
    s.trim,
    s.len,
);

seq_and_bytes(
    b: Bytes,
    m: Map(int, int),
    s: Set(int),
    u_set: Set(int) | Set(Utf8String),
    flag_r: bool,
) = {
    u_rng = if flag_r { 0..<5 } else { 1..<6 };
    (
    b.concat(b),
    b.len(),
    len(b),
    len(m),
    len(s),
    len(0..<5),
    len(u_set),
    len(u_rng),
    m.len,
    s.len,
    (0..<5).len,
    m.keys,
    m.values,
    u_set.len,
    u_rng.len,
    )
};

peek_foldl_and_flatmap(xs: [int], flag: true) = (
    xs.flatMap(x -> [x, x + 1]),
    xs.foldl(-1, (a, x) -> a + x),
    xs.foldl(1.5, (a, _x) -> a),
    xs.foldl(1.0f32, (a, _x) -> a),
    xs.foldl(1.0f64, (a, _x) -> a),
    xs.foldl(true, (a, _x) -> a),
    xs.foldl("hi", (a, _x) -> a),
    xs.foldl(#tag, (a, _x) -> a),
    xs.foldl(flag, (a, _x) -> a),
    xs.foldl([], (a, _x) -> a),
    xs.foldl([1, 2], (a, _x) -> a),
    xs.foldl({ k: 1 }, (a, _x) -> a),
);

lower_coll_edges(m: Map(int, int), s: Set(int), b: Bytes, st: Utf8String, p: (int, int)) = {
    empty: Map(int, int) = {};
    r_open = 0..;
    _ = r_open;
    (empty, Map(p), m::len, s::len, b::len, st::len, (0..<5)::len, m::domain, 1 in m, 1 not in m, 1 in s, 1 not in s)
};
"#;
    check_and_elab(src, true);

    for bad in [
        "f(b: Bytes) = b.concat(42);",
        "f(b: Bytes) = b.get();",
        "f(b: Bytes) = b.get(\"bad\");",
        "f(b: Bytes) = b.slice(0);",
        "f() = len(0..);",
    ] {
        let (errs, _) = check_and_elab(bad, false);
        assert!(!errs.is_empty(), "expected error for `{bad}`");
    }
}

fn gen_partition_map_k_tags(k: usize) -> String {
    let mut src = String::with_capacity(k * 32 + 128);
    src.push_str("classify(xs: [int]) = xs.partitionMap(x -> match x { ");
    for i in 0..k {
        if i + 1 == k {
            let _ = write!(src, "_ -> #t{i}(x)");
        } else {
            let _ = write!(src, "{i} -> #t{i}(x), ");
        }
    }
    src.push_str(" });\n");
    src
}

fn gen_part_win_pipeline(n: usize) -> String {
    let mut src = String::with_capacity(n * 80 + 128);
    src.push_str("run(xs: [int]) -> int = {\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "    a_{i} = xs.windows(2).len + xs.distinct.len + xs.dedup.len;"
        );
    }
    src.push_str("    a_0\n};\n");
    src
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
}

#[test]
fn pmu_partition_map_closed_atom_union_scales_linearly_16_to_128() -> TestRes {
    let rep = check_scaling_fresh(
        "audit_partition_map_k_tags_64_to_512",
        64,
        3,
        |k| {
            let src = gen_partition_map_k_tags(k);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            black_box(typed.diags.as_slice().len());
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_part_win_check_and_elab_scales_linearly_32_to_256() -> TestRes {
    let rep = check_scaling_fresh(
        "audit_part_win_check_elab_32_to_256",
        32,
        3,
        |n| {
            let src = gen_part_win_pipeline(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            let zir = lower_unit_to_zir(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .expect("zir");
            black_box(zir.1.len());
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() {
    let quad = check_scaling_fresh(
        "audit_coll_neg_quadratic_tag_scan",
        64,
        3,
        |k| (0..k).collect::<Vec<usize>>(),
        |tags| {
            let mut groups: Vec<(usize, usize)> = Vec::new();
            for &t in &tags {
                if let Some(g) = groups.iter_mut().find(|(id, _)| *id == t) {
                    g.1 += 1;
                } else {
                    groups.push((t, 1));
                }
            }
            black_box(groups.len());
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for quadratic control, got {quad:?}"
    );

    let alloc = check_scaling_fresh(
        "audit_coll_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("linear alloc succeeds");
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
}
