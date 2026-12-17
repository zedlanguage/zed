//! Slice D7 Pre-`v0.0.1` Audit, Soundness, `>= 95.00%` Coverage Closure &
//! Core-0 Hardware-PMU `1x -> 8x` Scaling Suite for Top-Level `crates/zed-check/src/` Files.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::bimap::{E_DUP_BIMAP_KEY, E_DUP_BIMAP_VAL};
use zed_check::{check_module_source, check_unit, standard_prelude_with_collections};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

fn check_src_errors(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.to_string())
        .collect()
}

#[test]
fn member_resolution_map_getters_and_member_dispatch_soundness() -> TestRes {
    // Empty map API check via a zero-member module.
    let mut it0 = Interner::new();
    let (_p0, _r0, t0) = check_module_source(FileId(0), "id(x: int) -> int = x;", &mut it0);
    assert!(t0.member_resolutions.is_empty());
    assert_eq!(t0.member_resolutions.len(), 0);
    assert!(t0.member_resolutions.get(ExprId(0)).is_none());

    // Populated map via struct field, tuple field, and UFCS member access.
    let src = r#"
struct Pt { x: int, y: int }
sum_pt(p: Pt) -> int = p.x + p.y;
f(p: Pt, xs: [int]) -> int = sum_pt(p) + xs.len;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(typed.diags.is_empty(), "check: {:?}", typed.diags);

    assert!(!typed.member_resolutions.is_empty());
    assert!(!typed.member_resolutions.is_empty());
    let mut found_some = 0usize;
    for raw in 0..256u32 {
        if typed.member_resolutions.get(ExprId(raw)).is_some() {
            found_some += 1;
        }
    }
    assert_eq!(found_some, typed.member_resolutions.len());
    assert!(typed.member_resolutions.get(ExprId(u32::MAX)).is_none());
    Ok(())
}

#[test]
fn remap_filter_type_test_narrowing_positive_negated_and_non_matching_cases() -> TestRes {
    // Exercises remap_filter::narrow_remap_type_test across:
    // 1. Positive type test `x is int` -> narrows `[int | String]` to `[int]`,
    // 2. Negated type test `x is not int` -> narrows `[int | String]` to `[String]`,
    // 3. 2-param `(k, v) -> k is int` -> key != val_param (falls back cleanly),
    // 4. Non-name subject `(x -> (1 + 2) is int)` -> falls back cleanly.
    let src = r#"
keep_ints(m: Map(int, int | #err)) -> Map(int, int) = m.where(v -> v is int);
drop_ints(m: Map(int, int | #err)) -> Map(int, #err) = m.where(v -> v is not int);
by_key(m: Map(int, int | #err)) -> Map(int, int | #err) = m.where((k, v) -> k is int);
const_pred(m: Map(int, int | #err)) -> Map(int, int | #err) = m.where(v -> (1 + 2) is int);
"#;
    let errs = check_src_errors(src);
    assert!(
        errs.is_empty(),
        "unexpected filter narrowing errors: {errs:?}"
    );

    // Soundness negative control: claiming `x is int` produces `[String]` must be rejected!
    let bad = r#"
bad_ints(m: Map(int, int | #err)) -> Map(int, #err) = m.where(v -> v is int);
"#;
    let bad_errs = check_src_errors(bad);
    assert!(
        !bad_errs.is_empty(),
        "unsound filter return type must be rejected"
    );
    Ok(())
}

#[test]
fn slice_d7_soundness_matrix_bimap_interval_narrow_and_else_bubbling() -> TestRes {
    // 1. BiMap duplicate key & duplicate value errors fail closed.
    let dup_k = r#"f() -> (int <-> String) = { 1 <-> "a", 1 <-> "b" };"#;
    assert!(check_src_errors(dup_k).iter().any(|c| c == E_DUP_BIMAP_KEY));
    let dup_v = r#"f() -> (int <-> String) = { 1 <-> "a", 2 <-> "a" };"#;
    assert!(check_src_errors(dup_v).iter().any(|c| c == E_DUP_BIMAP_VAL));

    // 2. Valid BiMap, IntervalSet, arithmetic narrowing, and else failure-atom handling.
    let ok = r#"
valid_bimap() -> ((#add | #sub) <-> (0 | 1)) = { #add <-> 0, #sub <-> 1 };
arith_narrow(x: int) -> int {
    if x + 1 < 5 && x - 1 > 0 { x } else { 0 }
}
else_ok(xs: [int]) -> int = xs[0] else #outOfBounds -> 0;
"#;
    let ok_errs = check_src_errors(ok);
    assert!(ok_errs.is_empty(), "unexpected ok errors: {ok_errs:?}");

    // 3. Soundness negative control: unhandled failure atom in non-atom return type rejected.
    let bad_else = r#"
bad_index(xs: [int]) -> int = xs[0];
"#;
    assert!(!check_src_errors(bad_else).is_empty());
    Ok(())
}

fn build_scaled_check_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 180);
    out.push_str("struct Item { a: int, b: int }\n");
    for i in 0..n {
        let _ = writeln!(
            out,
            "fn_{0}(p: Item, m: Map(int, int | #err)) -> int \
             {{ m2 = m.where(v -> v is int); p.a + p.b + m2.len + {0} }}",
            i,
        );
    }
    out
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[slice_d7_pmu] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
            rep.work_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn pmu_slice_d7_check_unit_linear_8_to_64() -> TestRes {
    let rep = check_scaling_fresh(
        "slice_d7_check_unit_8_to_64",
        8,
        RUNS,
        |n| {
            let src = build_scaled_check_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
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
            black_box(typed.member_resolutions.len())
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("slice_d7_check_unit_8_to_64", &rep)
}

#[test]
fn pmu_slice_d7_member_res_o1_expect_zero_and_negative_controls() -> TestRes {
    let rep = check_scaling(
        "slice_d7_member_res_lookup_o1",
        8,
        RUNS,
        |n| {
            let src = build_scaled_check_source(n);
            let mut interner = Interner::new();
            let (_p, _r, typed) = check_module_source(FileId(0), &src, &mut interner);
            typed.member_resolutions
        },
        |map| {
            let mut acc = 0usize;
            for raw in 0..1024u32 {
                acc += usize::from(map.get(ExprId(raw)).is_some());
                acc += map.len();
                acc += usize::from(map.is_empty());
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= O1_MAX_RATIO,
        "O(1) ratio {:.2}x > {O1_MAX_RATIO}",
        rep.work_ratio
    );
    eprintln!(
        "[slice_d7_pmu] slice_d7_member_res_lookup_o1: {:?} work={:.2}x ({}->{}) bytes={}->{}",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );

    // Negative control 1: O(n^2) work must trip WorkLimitExceeded.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // Negative control 2: unexpected heap allocation must trip UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        3,
        |n| n,
        |n| {
            let v = vec![1u64; *n];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
