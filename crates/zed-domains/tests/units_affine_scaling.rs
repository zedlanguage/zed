//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `zed-domains::units_affine`
//! (`R6-01a/affine-log`):
//! 1. `units_shortest_index_build_and_query_64_to_512`: `$O(\sum s \log s)` build + `$O(d \log d)` query (`<= 9.0x` work & bytes, `MustAllocate`).
//! 2. `units_fma_cross_unit_cmp_zero_alloc_1024_to_8192`: FMA error-free exact float cross-unit comparisons (`<= 9.0x` work, **`ExpectZero` `0 -> 0 B`**).
//! 3. `units_affine_and_log_ops_1024_to_8192`: `O(1)` affine point & logarithmic unit ops (`<= 9.0x` work & bytes).
//! 4. `units_batch_conversion_planning_128_to_1024`: batch `.to(t)` + implicit rescale + canonical formatting (`<= 9.0x` work & bytes).
//! 5. Quadratic & `ExpectZero` negative controls proving every check can fail.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::units::{Unit, UnitDef, UnitRegistry, build_prelude_registry};
use zed_domains::units_affine::{
    AffinePointOp, CmpKind, ConstNumericVal, LogUnitOp, NumericKind, ShortestUnitIndex,
    check_log_op, check_point_op, cmp_float_scaled_f64, eval_cross_unit_cmp,
    format_diagnostic_bytes, format_diagnostic_unit, plan_cross_unit_cmp, plan_explicit_conversion,
    plan_implicit_rescale,
};
use zed_intern::Interner;
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear_alloc(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!report.above_preferred, "{} above preferred", report.name);
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

#[test]
fn units_affine_pmu_scaling_and_negative_controls() {
    // 1. ShortestUnitIndex O(sum s log s) build + O(d log d) query (64 -> 512).
    let shortest_rep = check_scaling_allocating(
        "units_shortest_index_build_and_query_64_to_512",
        64,
        5,
        |n| {
            let mut int = Interner::new();
            let mut reg = UnitRegistry::new();
            for b in ["a", "b", "c", "d", "e", "f"] {
                let _ = reg.register_def(UnitDef::base(b));
            }
            let mut queries: Vec<Unit> = Vec::with_capacity(n);
            for i in 0..n {
                let name = format!("Al{i}");
                let p1 = (i % 5) + 1;
                let p2 = ((i / 5) % 5) + 1;
                let p3 = ((i / 25) % 4) + 1;
                let expr = format!("a^{p1} b^{p2}/(c^{p3} d)");
                let _ = reg.register_def(UnitDef::derived(name, expr));
            }
            let _ = reg.ensure_expanded(&mut int);
            for i in 0..n {
                let p1 = (i % 5) + 1;
                let p2 = ((i / 5) % 5) + 1;
                let p3 = ((i / 25) % 4) + 1;
                let q_expr = if i % 2 == 0 {
                    format!("a^{p1} b^{p2}/(c^{p3} d)")
                } else {
                    format!("a^{p1} b^{p2} e/(c^{p3} d)")
                };
                if let Ok(u) = reg.resolve_text(&q_expr, &mut int) {
                    queries.push(u);
                }
            }
            (reg, int, queries)
        },
        |(reg, int, queries)| {
            let index = ShortestUnitIndex::build(reg);
            let mut hits = 0usize;
            for q in queries {
                if let Some(s) = index.query_shortest(q, reg, int) {
                    hits += s.factor_count;
                }
            }
            black_box(hits);
        },
    )
    .expect("units_shortest_index_build_and_query_64_to_512 must run");
    log_report(&shortest_rep);
    assert_linear_alloc(&shortest_rep);

    // 2. Exact FMA cross-unit float comparisons: strictly ZERO heap allocations (1,024 -> 8,192).
    let mut int = Interner::new();
    let (mut prelude, _) = build_prelude_registry(&mut int).expect("prelude must build");
    let ugib = prelude.resolve_text("GiB", &mut int).expect("GiB");
    let ugb = prelude.resolve_text("GB", &mut int).expect("GB");
    let plan_gib_gb = plan_cross_unit_cmp(
        &prelude,
        &int,
        &ugib,
        &ugb,
        NumericKind::F64,
        NumericKind::F64,
        None,
        CmpKind::Gt,
    )
    .expect("GiB vs GB plan");
    let fma_rep = check_scaling(
        "units_fma_cross_unit_cmp_zero_alloc_1024_to_8192",
        1024,
        7,
        |n| {
            let mut pairs = Vec::with_capacity(n);
            let p3 = Int::from(3);
            let q1 = Int::one();
            for i in 0..n {
                let x = 1.0 + (i as f64) * 1e-6;
                let y = x * 1.073_741_824;
                pairs.push((ConstNumericVal::from_f64(x), ConstNumericVal::from_f64(y)));
            }
            (pairs, p3, q1)
        },
        |(pairs, p3, q1)| {
            let mut trues = 0usize;
            for (i, (lhs, rhs)) in pairs.iter().enumerate() {
                if eval_cross_unit_cmp(&plan_gib_gb, lhs, rhs, CmpKind::Gt).unwrap_or(false) {
                    trues += 1;
                }
                let xf = f64::from_bits(1.0_f64.to_bits() + (i as u64 & 7) + 1);
                if cmp_float_scaled_f64(xf, p3, xf * 3.0, q1).is_some() {
                    trues += 1;
                }
            }
            black_box(trues);
        },
    )
    .expect("units_fma_cross_unit_cmp_zero_alloc_1024_to_8192 must run");
    log_report(&fma_rep);
    assert!(
        fma_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(fma_rep.work_ratio <= PREFERRED_RATIO);
    assert!(
        fma_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "FMA cross-unit comparison must allocate 0 bytes, got {} -> {}",
        fma_rep.bytes_small,
        fma_rep.bytes_large
    );

    // 3. O(1) affine point & logarithmic unit operations (1,024 -> 8,192).
    let ucel = prelude.resolve_text("°C", &mut int).expect("°C");
    let ukel = prelude.resolve_text("K", &mut int).expect("K");
    let ulog_m = prelude.resolve_text("log(m)", &mut int).expect("log(m)");
    let ulog_s = prelude.resolve_text("log(s)", &mut int).expect("log(s)");
    let ops_rep = check_scaling_allocating(
        "units_affine_and_log_ops_1024_to_8192",
        1024,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                if let Ok(out) =
                    check_point_op(&prelude, &int, AffinePointOp::Add, &ucel, Some(&ukel))
                {
                    acc += usize::from(out.result_unit.is_point());
                }
                let op = if i % 2 == 0 {
                    LogUnitOp::Add
                } else {
                    LogUnitOp::Sub
                };
                if let Ok(u) = check_log_op(&op, &ulog_m, Some(&ulog_s)) {
                    acc += u.vec.len();
                }
            }
            black_box(acc);
        },
    )
    .expect("units_affine_and_log_ops_1024_to_8192 must run");
    log_report(&ops_rep);
    assert_linear_alloc(&ops_rep);

    // 4. Batch conversion planning & diagnostic formatting (128 -> 1,024).
    let idx = ShortestUnitIndex::build(&prelude);
    let ukm = prelude.resolve_text("km", &mut int).expect("km");
    let um = prelude.resolve_text("m", &mut int).expect("m");
    let uj = prelude.resolve_text("J", &mut int).expect("J");
    let udeg = prelude.resolve_text("°", &mut int).expect("°");
    let urad = prelude.resolve_text("rad", &mut int).expect("rad");
    let ulog10_km = prelude
        .resolve_text("log10(km)", &mut int)
        .expect("log10(km)");
    let ulog10_m = prelude
        .resolve_text("log10(m)", &mut int)
        .expect("log10(m)");
    let conv_rep = check_scaling_allocating(
        "units_batch_conversion_planning_128_to_1024",
        128,
        5,
        |n| {
            let sizes: Vec<Int> = (0..n)
                .map(|i| Int::from(((i as i64) + 1) * 1_048_576))
                .collect();
            sizes
        },
        |sizes| {
            let mut acc = 0usize;
            for (i, sz) in sizes.iter().enumerate() {
                let c = ConstNumericVal::from_f64(20.0 + (i as f64));
                if let Ok(p) = plan_implicit_rescale(
                    &prelude,
                    &int,
                    &ucel,
                    &ukel,
                    NumericKind::F64,
                    Some(&c),
                    false,
                    false,
                ) {
                    acc += usize::from(p.is_zero_cost());
                }
                if let Ok(p) = plan_explicit_conversion(&prelude, &int, &ukm, &um, NumericKind::Rat)
                {
                    acc += usize::from(p.dst_unit.is_linear());
                }
                if let Ok(p) =
                    plan_explicit_conversion(&prelude, &int, &udeg, &urad, NumericKind::F64)
                {
                    acc += usize::from(p.dst_unit.is_linear());
                }
                if let Ok(p) = plan_explicit_conversion(
                    &prelude,
                    &int,
                    &ulog10_km,
                    &ulog10_m,
                    NumericKind::Rat,
                ) {
                    acc += usize::from(p.dst_unit.is_log());
                }
                acc += format_diagnostic_unit(&uj, &idx, &prelude, &int).len();
                acc += format_diagnostic_bytes(sz).len();
            }
            black_box(acc);
        },
    )
    .expect("units_batch_conversion_planning_128_to_1024 must run");
    log_report(&conv_rep);
    assert_linear_alloc(&conv_rep);

    // 5. Quadratic negative control MUST fail (`WorkLimitExceeded`).
    let quad_neg = check_scaling(
        "units_affine_quadratic_negative_control",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) as u64).wrapping_mul(31));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected, got {quad_neg:?}"
    );
    println!("quadratic negative control rejected as expected: {quad_neg:?}");

    // 6. ExpectZero negative control MUST fail when closure allocates.
    let alloc_neg = check_scaling(
        "units_affine_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )
    .expect("ExpectZero negative control measurement must run");
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero negative control must reject allocating closure"
    );
    println!("ExpectZero negative control rejected as expected");
}
