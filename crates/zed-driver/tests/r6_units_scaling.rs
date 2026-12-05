//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R6-01a/unit-check`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `r6_unit_check_bidir_expr_64_to_512`: bidirectional `UnitArena` expression
//!    checking (`<= 9.0x` work & bytes, `MustAllocate`).
//! 2. `r6_unit_check_rescale_and_cmp_128_to_1024`: lossless rescaling, explicit
//!    `.to(t)`, and exact cross-unit comparisons (`<= 9.0x` work & bytes, `MustAllocate`).
//! 3. `r6_unit_check_poly_unify_64_to_512`: sparse exact-`Rat` Gaussian
//!    polymorphic unit unification & instantiation (`<= 9.0x` work & bytes, `MustAllocate`).
//! 4. `r6_unit_check_assumed_and_lookup_zero_alloc_1024_to_8192`: `O(1)` 1-bit
//!    `assumedUnits` propagation, function-subtyping checks, and whole-name unit
//!    lookup (`<= 9.0x` work, **`ExpectZero` `0 -> 0 B`**).
//! 5. Quadratic & `ExpectZero` allocating negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_check::unit_check::{
    AssumedFlagOp, BinaryUnitOp, CmpKind, ConstNumericVal, GradedUnit, NumericKind, PolyParamSpec,
    PolyUnitType, PolyUnitUnifier, QuantityType, RescaleSite, UnitArena, UnitCheckContext,
    UnitCheckEnv, UnitCheckMode, UnitExpr, UnitOrigin, UnitTerm, UnitVarId, check_arg_rescale,
    check_explicit_to, check_unit_comparison, check_unit_expr, fn_param_subtype_ok,
    fn_return_subtype_ok, instantiate_poly_call, propagate_assumed_flag,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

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
fn r6_units_pmu_scaling_and_negative_controls() {
    let sp = Span::synthetic();
    let mut base_int = Interner::new();
    let mut base_env = UnitCheckEnv::with_prelude(&mut base_int).expect("prelude env");
    let u_m = base_env
        .resolve_unit_text("m", &mut base_int, sp)
        .expect("m");
    let u_km = base_env
        .resolve_unit_text("km", &mut base_int, sp)
        .expect("km");
    let u_s = base_env
        .resolve_unit_text("s", &mut base_int, sp)
        .expect("s");
    let u_bit = base_env
        .resolve_unit_text("bit", &mut base_int, sp)
        .expect("bit");
    let u_byte = base_env
        .resolve_unit_text("B", &mut base_int, sp)
        .expect("B");
    let u_cel = base_env
        .resolve_unit_text("°C", &mut base_int, sp)
        .expect("°C");
    let u_kel = base_env
        .resolve_unit_text("K", &mut base_int, sp)
        .expect("K");

    // 1. Bidirectional `UnitArena` expression checking (64 -> 512, MustAllocate).
    let bidir_rep = check_scaling_allocating(
        "r6_unit_check_bidir_expr_64_to_512",
        64,
        5,
        |n| {
            let mut arena = UnitArena::new();
            let q_m = QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written);
            let q_s = QuantityType::strict(NumericKind::F64, u_s.clone(), UnitOrigin::Written);
            let e_m = arena.alloc(UnitExpr::Lit(q_m), sp);
            let e_s = arena.alloc(UnitExpr::Lit(q_s), sp);
            let mut cur = arena.alloc(
                UnitExpr::Binary {
                    op: BinaryUnitOp::Div,
                    lhs: e_m,
                    rhs: e_s,
                },
                sp,
            );
            for i in 0..n {
                let vel = arena.alloc(
                    UnitExpr::Binary {
                        op: BinaryUnitOp::Div,
                        lhs: e_m,
                        rhs: e_s,
                    },
                    sp,
                );
                let op = if i % 2 == 0 {
                    BinaryUnitOp::Add
                } else {
                    BinaryUnitOp::Sub
                };
                cur = arena.alloc(
                    UnitExpr::Binary {
                        op,
                        lhs: cur,
                        rhs: vel,
                    },
                    sp,
                );
            }
            (
                arena,
                cur,
                RefCell::new((base_env.clone(), base_int.clone())),
            )
        },
        |(arena, root, cell)| {
            let mut guard = cell.borrow_mut();
            let (env, int) = &mut *guard;
            let ctx = UnitCheckContext::default();
            let res = check_unit_expr(env, arena, &ctx, *root, &UnitCheckMode::Synth, int)
                .expect("bidir unit chain");
            black_box(res.ty.effective_unit().vec.len());
        },
    )
    .expect("r6_unit_check_bidir_expr_64_to_512 must run");
    log_report(&bidir_rep);
    assert_linear_alloc(&bidir_rep);

    // 2. Lossless rescaling + explicit `.to(t)` + exact cross-unit comparisons (128 -> 1,024, MustAllocate).
    let resc_rep = check_scaling_allocating(
        "r6_unit_check_rescale_and_cmp_128_to_1024",
        128,
        5,
        |n| {
            let mut bits = Vec::with_capacity(n);
            let mut temps = Vec::with_capacity(n);
            for i in 0..n {
                let b_val = ((i as i64) + 1) * 16;
                bits.push(
                    QuantityType::strict(NumericKind::Int, u_bit.clone(), UnitOrigin::Written)
                        .with_const(ConstNumericVal::Int(Int::from(b_val))),
                );
                temps.push(
                    QuantityType::strict(NumericKind::F64, u_cel.clone(), UnitOrigin::Written)
                        .with_const(ConstNumericVal::from_f64(20.0 + (i as f64) * 0.25)),
                );
            }
            let q_byte1 =
                QuantityType::strict(NumericKind::Int, u_byte.clone(), UnitOrigin::Written)
                    .with_const(ConstNumericVal::Int(Int::from(1)));
            let q_km1 = QuantityType::strict(NumericKind::F64, u_km.clone(), UnitOrigin::Written);
            let g_byte = GradedUnit::assumed(u_byte.clone());
            let g_kel = GradedUnit::strict(u_kel.clone());
            (
                bits,
                temps,
                q_byte1,
                q_km1,
                g_byte,
                g_kel,
                RefCell::new((base_env.clone(), base_int.clone())),
            )
        },
        |(bits, temps, q_byte1, q_km1, g_byte, g_kel, cell)| {
            let mut guard = cell.borrow_mut();
            let (env, int) = &mut *guard;
            let mut acc = 0usize;
            for (b, t) in bits.iter().zip(temps.iter()) {
                if let Ok(r) = check_arg_rescale(
                    env,
                    b,
                    Some(g_byte),
                    NumericKind::Int,
                    false,
                    RescaleSite::Parameter,
                    int,
                    sp,
                ) {
                    acc += usize::from(r.plan.is_zero_cost());
                }
                if let Ok(r) = check_arg_rescale(
                    env,
                    t,
                    Some(g_kel),
                    NumericKind::F64,
                    false,
                    RescaleSite::Parameter,
                    int,
                    sp,
                ) {
                    acc += usize::from(r.plan.is_zero_cost());
                }
                if let Ok(c) = check_unit_comparison(env, b, q_byte1, CmpKind::Gt, int, sp) {
                    acc += usize::from(c.folded_bool.unwrap_or(false));
                }
                if let Ok(cv) = check_explicit_to(env, q_km1, "m", int, sp) {
                    acc += cv.result.effective_unit().vec.len();
                }
            }
            black_box(acc);
        },
    )
    .expect("r6_unit_check_rescale_and_cmp_128_to_1024 must run");
    log_report(&resc_rep);
    assert_linear_alloc(&resc_rep);

    // 3. Sparse exact-`Rat` Gaussian polymorphic unit unification & instantiation (64 -> 512, MustAllocate).
    let poly_rep = check_scaling_allocating(
        "r6_unit_check_poly_unify_64_to_512",
        64,
        5,
        |n| {
            let mut int = base_int.clone();
            let fn_sym = int.intern("chain_poly");
            let p_sym = int.intern("p");
            let tm = UnitTerm::known(u_m.vec.clone());
            let ts = UnitTerm::known(u_s.vec.clone());
            let two = Rat::from_int(Int::from(2));
            let mut unifier = PolyUnitUnifier::new();
            let mut vars = Vec::with_capacity(n);
            for _ in 0..n {
                vars.push(unifier.fresh_var());
            }
            // Banded sparse chain leaving `vars[0]` free and expressing `vars[k]` in terms of `vars[0]`.
            for k in 0..(n - 1) {
                let vk = UnitTerm::var(vars[k]);
                let vk1 = UnitTerm::var(vars[k + 1]);
                if k % 2 == 0 {
                    unifier.constrain_mul(vk1, &vk, &tm);
                } else {
                    unifier.constrain_div(vk1, &vk, &ts);
                }
            }
            let out_v = unifier.fresh_var();
            unifier.constrain_pow(UnitTerm::var(out_v), &UnitTerm::var(vars[n - 1]), &two);
            let params = vec![PolyParamSpec {
                name: p_sym,
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(vars[0]),
                assumed: false,
            }];
            let q_arg = QuantityType::strict(NumericKind::F64, u_m.clone(), UnitOrigin::Written);
            (unifier, fn_sym, params, out_v, q_arg, int)
        },
        |(unifier, fn_sym, params, out_v, q_arg, int)| {
            let scheme = unifier
                .generalize_scheme(
                    &base_env,
                    *fn_sym,
                    params.clone(),
                    NumericKind::F64,
                    PolyUnitType::var(*out_v),
                    false,
                    int,
                    sp,
                )
                .expect("poly chain must solve");
            let inst =
                instantiate_poly_call(&base_env, &scheme, std::slice::from_ref(q_arg), int, sp)
                    .expect("poly instantiation must succeed");
            black_box(inst.result.effective_unit().vec.len() + usize::from(UnitVarId(0).0 == 0));
        },
    )
    .expect("r6_unit_check_poly_unify_64_to_512 must run");
    log_report(&poly_rep);
    assert_linear_alloc(&poly_rep);

    // 4. Zero-allocation `O(1)` assumed flag propagation + function subtyping + whole-name lookup (1,024 -> 8,192, ExpectZero).
    let g_strict = GradedUnit::strict(u_byte.clone());
    let g_assumed = GradedUnit::assumed(u_byte);
    let lookup_keys: &[&str] = &[
        "m",
        "km",
        "s",
        "ms",
        "Hz",
        "N",
        "Pa",
        "J",
        "W",
        "°C",
        "K",
        "rad",
        "B",
        "bit",
        "KiB",
        "Gbit",
        "char16",
        "codepoint",
    ];
    let zero_rep = check_scaling(
        "r6_unit_check_assumed_and_lookup_zero_alloc_1024_to_8192",
        1_024,
        7,
        |n| {
            let mut keys = Vec::with_capacity(n);
            for i in 0..n {
                keys.push(lookup_keys[i % lookup_keys.len()]);
            }
            keys
        },
        |keys| {
            let mut hits = 0usize;
            for (i, &k) in keys.iter().enumerate() {
                hits += usize::from(base_env.lookup_unit_name(k));
                let op = match i & 3 {
                    0 => AssumedFlagOp::AddSubMinMaxClamp,
                    1 => AssumedFlagOp::Mul,
                    2 => AssumedFlagOp::Div,
                    _ => AssumedFlagOp::NegOrAbs,
                };
                hits += usize::from(propagate_assumed_flag(op, Some(true), None));
                hits += usize::from(fn_param_subtype_ok(Some(&g_assumed), Some(&g_strict)));
                hits += usize::from(fn_return_subtype_ok(Some(&g_strict), Some(&g_assumed)));
            }
            black_box(hits);
        },
    )
    .expect("r6_unit_check_assumed_and_lookup_zero_alloc_1024_to_8192 must run");
    log_report(&zero_rep);
    assert!(
        zero_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(zero_rep.work_ratio <= PREFERRED_RATIO);
    assert!(
        zero_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "assumed flag + subtyping + lookup must allocate 0 bytes, got {} -> {}",
        zero_rep.bytes_small,
        zero_rep.bytes_large
    );

    // 5a. Quadratic negative control MUST fail with `WorkLimitExceeded`.
    let quad_neg = check_scaling(
        "r6_units_quadratic_negative_control",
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
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_neg:?}"
    );

    // 5b. `ExpectZero` negative control MUST fail when allocations happen.
    let alloc_neg = check_scaling(
        "r6_units_expect_zero_negative_control",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("allocating negative control must measure");
    assert!(
        matches!(
            alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must reject allocating closure"
    );
}
