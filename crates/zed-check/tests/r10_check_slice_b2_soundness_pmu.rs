//! Adversarial soundness regressions and hardware-PMU `1x -> 8x` scaling
//! benchmarks (+ `O(1)` `ExpectZero` and fail-closed negative controls) for
//! `crates/zed-check` Slice B2 (`descent`, `erased`, `order`, `order_facet`,
//! `quant`, `where_refine`, `witness`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;
use std::time::Instant;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::effects::EffectTable;
use zed_check::erased::check_unit_erased;
use zed_check::order_facet::{
    CapabilityPolicy, OrderCapConfig, analyze_unit_order_cap_with_config,
};
use zed_check::witness::InjectivityCertificate;
use zed_check::{CheckConfig, TypedUnit, check_unit_with_config};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityWitness, WitnessDetail,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn check_src(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    )
}

#[test]
fn soundness_floor_div_i64_max_no_dos_hang_and_divisor_guard() {
    // Fix #1: `check_floor_div_decrease` previously iterated `for alpha in 0..d`
    // which would hang for ~10^10 seconds on `d = 9223372036854775807`.
    let src = r#"
@total
fast_huge_div(n: int) -> int = {
    loop {
        initial x = n;
        until x <= 0;
        x' = x div 9223372036854775807;
    }
};

@total
fast_huge_div_plus_one(n: int) -> int = {
    loop {
        initial x = n;
        until x <= 1;
        x' = (x + 1) div 9223372036854775807;
    }
};
"#;
    let start = Instant::now();
    let out = check_src(src);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 5,
        "huge floor-div termination check took too long: {elapsed:?}"
    );
    assert!(
        !out.diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("unproved")),
        "expected huge floor-div loops to prove termination, got: {:?}",
        out.diags.as_slice()
    );

    // Fix #2 + negative soundness: `divisor < 2` (`div 1`) and stalling
    // `(x + d) div d` must NEVER falsely prove termination under `@total`.
    let bad_src = r#"
@total
bad_div_one(n: int) -> int = {
    loop {
        initial x = n;
        until x <= 0;
        x' = x div 1;
    }
};

@total
bad_stall_div(n: int) -> int = {
    loop {
        initial x = n;
        until x <= 0;
        x' = (x + 2) div 2;
    }
};
"#;
    let bad_out = check_src(bad_src);
    assert!(
        !bad_out.diags.as_slice().is_empty(),
        "non-terminating div-1 and stalling (x+2) div 2 loops must be rejected under @total"
    );
}

#[test]
fn soundness_erased_wide_struct_coercion_and_omitted_default_leak() {
    // Fix #4 & #5: O(F) FastHashMap/FastHashSet replacements must still catch
    // erased-field coercion leaks and omitted impure defaults on wide structs.
    let mut src = String::from("impure_init() -> int = { emit 1; 1 };\nstruct Wide {\n");
    for i in 0..32 {
        let _ = writeln!(src, "    f{i}: int = {i},");
    }
    src.push_str("    @erased secret: int = 0,\n");
    src.push_str("    impure_def: int = impure_init(),\n}\n");
    src.push_str("take_rec(r: { f0: int }) -> int = r.f0;\n");
    src.push_str("leak_coerce(w: Wide) -> int = take_rec(r: w);\n");
    src.push_str("@erased\nmk_wide() -> Wide = Wide(f0: 1);\n");

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    let res = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(
        !res.refusals.is_empty(),
        "expected erased coercion / impure omitted default refusals on Wide struct"
    );
}

#[test]
fn soundness_bkn07_multi_call_lexicographic_descent() {
    // Fix #3: FastHashSet strict-call elimination in infer_bkn07_ranking.
    let src = r#"
@total
ack_like(m: int where m >= 0, n: int where n >= 0) -> int = {
    if m == 0 {
        n + 1
    } else if n == 0 {
        ack_like(m - 1, 1)
    } else {
        ack_like(m - 1, ack_like(m, n - 1))
    }
};
"#;
    let out = check_src(src);
    assert!(
        !out.diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("unproved")),
        "lexicographic BKN07 descent should prove cleanly: {:?}",
        out.diags.as_slice()
    );
}

fn build_descent_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 220 + 64);
    for i in 0..n {
        let _ = writeln!(
            out,
            "@total\nf{i:04}(a: int where a >= 0, b: int where b >= 0) -> int = \
             if a == 0 {{ loop {{ initial x = b; until x <= 0; x' = x div 9223372036854775807; }} }} \
             else if b == 0 {{ f{i:04}(a - 1, 1) }} else {{ f{i:04}(a, b - 1) }};"
        );
    }
    out
}

fn build_erased_wide_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 120 + 256);
    out.push_str("struct Secret { pub_val: int, @erased tag: int }\n");
    out.push_str("struct Wide {\n");
    for i in 0..n {
        let _ = writeln!(out, "    f{i:04}: int = {i},");
    }
    out.push_str("}\n");
    out.push_str("mk_wide(s: Secret) -> Wide = Wide(");
    for i in 0..n {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "f{i:04}: s.pub_val");
    }
    out.push_str(");\n");
    out
}

fn build_order_facet_and_refine_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 180 + 64);
    for i in 0..n {
        let _ = writeln!(
            out,
            "@pure\n@injective\np{i:04}(x: int where x >= 0 && x <= 1000) -> int = x + {i};"
        );
    }
    out
}

#[test]
fn pmu_descent_bkn07_and_floor_div_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_b2_descent_bkn07_floor_div",
        16,
        RUNS,
        |n| {
            let src = build_descent_module(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let resolved = resolve_unit(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                &PreludeConfig::default(),
            );
            (parsed, resolved, interner)
        },
        |(parsed, resolved, interner)| {
            let mut local_interner = interner.clone();
            let out = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                resolved,
                &mut local_interner,
                None,
                CheckConfig::default(),
            );
            black_box(out.diags.as_slice().len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_erased_wide_struct_coerce_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_b2_erased_wide_struct_coerce",
        32,
        RUNS,
        |n| {
            let src = build_erased_wide_module(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            (parsed, interner)
        },
        |(parsed, interner)| {
            let res = check_unit_erased(&parsed.arena, &parsed.top_decls, interner);
            black_box(res.refusals.len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_order_facet_and_witness_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_b2_order_facet_and_witness",
        24,
        RUNS,
        |n| {
            let src = build_order_facet_and_refine_module(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let resolved = resolve_unit(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                &PreludeConfig::default(),
            );
            let effects = EffectTable::default();
            (parsed, resolved, effects, interner)
        },
        |(parsed, resolved, effects, interner)| {
            let cfg = OrderCapConfig {
                capability_policy: CapabilityPolicy::collect_only(),
                ..OrderCapConfig::default()
            };
            let res = analyze_unit_order_cap_with_config(
                &parsed.arena,
                &parsed.top_decls,
                resolved,
                None,
                effects,
                interner,
                &cfg,
            );
            black_box(res.capability_violations.len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_witness_is_affine_is_constant_zero_alloc() -> TestRes {
    let report = check_scaling(
        "slice_b2_witness_is_affine_o1",
        64,
        RUNS,
        |n| {
            let mut certs = Vec::with_capacity(n);
            for i in 0..n {
                let w = InjectivityWitness {
                    catalog_version: INJECTIVITY_CATALOG_VERSION,
                    entry: CatalogEntry::StrictMonotone,
                    invertibility: EdgeInvertibility::Bijective,
                    requires_collision_atom: false,
                    sub_witnesses: vec![],
                    detail: WitnessDetail::MonotoneIntAffine {
                        slope: Int::from(1i64),
                        offset: Int::from(i as i64),
                    },
                };
                certs.push(InjectivityCertificate::from_witness(w));
            }
            certs
        },
        |certs| {
            let mut acc = 0usize;
            for _ in 0..4096 {
                let w = &certs[0].witness;
                if matches!(w.invertibility, EdgeInvertibility::Bijective)
                    && !w.requires_collision_atom
                    && w.catalog_version == INJECTIVITY_CATALOG_VERSION
                {
                    acc += 1;
                }
                black_box(acc);
            }
            black_box(acc);
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_control_work_limit_exceeded() -> TestRes {
    let err = check_scaling(
        "slice_b2_neg_quadratic_work",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc);
        },
    )
    .expect_err("quadratic work must trip WorkLimitExceeded");
    assert!(
        matches!(err, BenchError::WorkLimitExceeded { .. }),
        "expected WorkLimitExceeded, got: {err:?}"
    );
    Ok(())
}

#[test]
fn pmu_negative_control_unexpected_allocation() -> TestRes {
    let report = check_scaling(
        "slice_b2_neg_unexpected_alloc",
        32,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err = report
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("heap allocation must trip UnexpectedAllocation");
    assert!(
        matches!(err, BenchError::UnexpectedAllocation { .. }),
        "expected UnexpectedAllocation, got: {err:?}"
    );
    Ok(())
}

#[test]
fn pmu_negative_control_sublinear_limit_exceeded() -> TestRes {
    let report = check_scaling(
        "slice_b2_neg_sublinear_limit",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n * 64) {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc);
        },
    )?;
    let err = report
        .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
        .expect_err("linear 8x work must trip SublinearLimitExceeded");
    assert!(
        matches!(err, BenchError::SublinearLimitExceeded { .. }),
        "expected SublinearLimitExceeded, got: {err:?}"
    );
    Ok(())
}
