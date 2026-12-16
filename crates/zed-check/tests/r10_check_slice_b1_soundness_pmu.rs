//! Deep Pre-`v0.0.1` Audit soundness regressions, `ad/wire*` coverage closure,
//! and pinned hardware-PMU `1x -> 8x` scaling benchmarks for `crates/zed-check` Slice B1
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -p zed-check --test r10_check_slice_b1_soundness_pmu -- --test-threads=1 --nocapture`).

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::algebras::{CdRat, ExactIntOp, check_exact_int_domain_call};
use zed_check::error_bounds::{NumericCarrier, is_exact_const_in_carrier};
use zed_check::inexact::{is_exact_pow2_rat, is_pow2_scale_proved_exact};
use zed_check::linalg::{
    EinsumSpec, LinalgOpKind, StructuredMatrixKind, check_batched_matmul, check_einsum,
    closure_matmul, plan_dispatch,
};
use zed_check::tensor::{
    ShapeAxis, ShapeUnifier, SizeExpr, SizeVarScope, TensorCarrier, TensorShape, TensorType,
    lower_shape_dim_expr,
};
use zed_check::unit_check::{
    BinaryUnitOp, QuantityType, UnitArena, UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitExpr,
    UnitOrigin, check_unit_expr,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_domains::units::Unit;
use zed_domains::units_affine::NumericKind;
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::FloatKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_alloc(rep: &ScalingReport) {
    println!(
        "[slice_b1_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
            .is_ok(),
        "{} work {:.2}x < 4.0x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must allocate",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn b1_soundness_i32_min_exp_and_fixed_carrier_bounds() {
    // 1. Regression: float literal with `i32::MIN` exponent (`1.0e-2147483648`) must NOT panic.
    let src = "f() -> f64 = 1.0e-2147483648;\n";
    let mut interner = Interner::new();
    let (_p, _r, _t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);

    // 2. Regression: `is_exact_const_in_carrier` for `Fixed` must enforce sign & integer range.
    let u8_8 = NumericCarrier::Fixed {
        int_bits: 8,
        frac_bits: 8,
        signed: false,
    };
    assert!(is_exact_const_in_carrier(&Rat::zero(), u8_8));
    assert!(is_exact_const_in_carrier(
        &Rat::new(Int::from(511), Int::from(2)).unwrap(),
        u8_8
    ));
    assert!(!is_exact_const_in_carrier(
        &Rat::from_int(Int::from(-1)),
        u8_8
    ));
    assert!(!is_exact_const_in_carrier(
        &Rat::from_int(Int::from(256)),
        u8_8
    ));

    let s8_4 = NumericCarrier::Fixed {
        int_bits: 8,
        frac_bits: 4,
        signed: true,
    };
    assert!(is_exact_const_in_carrier(
        &Rat::from_int(Int::from(-128)),
        s8_4
    ));
    assert!(!is_exact_const_in_carrier(
        &Rat::from_int(Int::from(-129)),
        s8_4
    ));
    assert!(is_exact_const_in_carrier(
        &Rat::from_int(Int::from(127)),
        s8_4
    ));
    assert!(!is_exact_const_in_carrier(
        &Rat::from_int(Int::from(128)),
        s8_4
    ));

    // 3. Regression: huge `base^64` in tensor extent falls back cleanly to NonLinearSize::Pow.
    let big_pow_src =
        "f() -> int = 10000000000000000000000000000000000000000000000000000000000000000 ^ 64;\n";
    let mut interner2 = Interner::new();
    let parsed = parse_module(FileId(0), big_pow_src, &mut interner2);
    if let Some(zed_syntax::ast::Decl::Function { body, .. }) =
        parsed.top_decls.first().and_then(|&d| parsed.arena.decl(d))
    {
        let mut scope = SizeVarScope::new();
        let mut unifier = ShapeUnifier::new();
        let sz = lower_shape_dim_expr(
            0,
            *body,
            &parsed.arena,
            &interner2,
            &mut unifier,
            &mut scope,
        )
        .unwrap();
        assert!(matches!(
            sz,
            SizeExpr::NonLinear(zed_check::tensor::NonLinearSize::Pow { .. })
        ));
    }

    // 4. Regression: `is_pow2_scale_proved_exact` & `is_exact_pow2_rat` edge cases.
    assert_eq!(is_exact_pow2_rat(&Rat::from_int(Int::from(8))), Some(3));
    assert_eq!(
        is_exact_pow2_rat(&Rat::new(Int::one(), Int::from(4)).unwrap()),
        Some(-2)
    );
    assert!(is_pow2_scale_proved_exact(
        &Rat::from_int(Int::from(1)),
        &Rat::from_int(Int::from(4)),
        3,
        false,
        FloatKind::F64
    ));
    assert!(!is_pow2_scale_proved_exact(
        &Rat::from_int(Int::from(-1)),
        &Rat::from_int(Int::from(1)),
        1,
        false,
        FloatKind::F64
    ));
    assert!(!is_pow2_scale_proved_exact(
        &Rat::from_int(Int::from(1)),
        &Rat::from_int(Int::from(2)),
        i32::MIN,
        true,
        FloatKind::F64
    ));
}

#[test]
fn b1_ad_wire_and_wire_rules_coverage_and_soundness() {
    let src = r#"
sq(x: f64) -> f64 = x * x;
kink_helper(x: f64) -> f64 = abs(x);
uses_kink_call(x: f64) -> f64 = kink_helper(x) + 1.0;
uses_kink_method(x: f64) -> f64 = x.abs() + 1.0;
call_sym_ops(x: f64) -> f64 {
  a = nnf(sq, x);
  b = cnf(sq, x);
  c = collect(sq, x);
  a + b + c
}
call_local_targets(x: f64) -> (f64, f64) {
  lam = (v: f64) -> v * v;
  (p1, t1) = jvp(lam, x, 1.0);
  inner = grad(sq);
  (p2, t2) = jvp(inner, x, 1.0);
  (p1 + p2, t1 + t2)
}
call_kinks(x: f64) -> (f64, f64) {
  (a0, a1) = jvp(uses_kink_call, x, 1.0);
  (b0, b1) = jvp(uses_kink_method, x, 1.0);
  (a0 + b0, a1 + b1)
}
"#;
    let mut interner = Interner::new();
    let (p, _r, _t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
}

#[test]
fn b1_pmu_scaling_1x_to_8x_o1_and_negative_controls() -> TestRes {
    // 1. Algebra rational & exact-int domain evaluation (1x -> 8x linear).
    let rep_alg = check_scaling(
        "slice_b1_algebra_rat_and_int_ops",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0i64;
            let q1 = CdRat::Quat([
                Rat::from_int(Int::from(1)),
                Rat::from_int(Int::from(2)),
                Rat::from_int(Int::from(3)),
                Rat::from_int(Int::from(4)),
            ]);
            let iv = Interval::closed(Bound::Finite(Int::from(4)), Bound::Finite(Int::from(1024)));
            for i in 0..n {
                let p = q1.pow_i32((i % 3) as i32 + 1).unwrap();
                let r = check_exact_int_domain_call(
                    ExactIntOp::Isqrt,
                    std::slice::from_ref(&iv),
                    Span::synthetic(),
                )
                .unwrap();
                acc = acc
                    .wrapping_add(p.components().len() as i64)
                    .wrapping_add(i64::from(r.hi().is_some()));
            }
            black_box(acc)
        },
    )?;
    assert_linear_alloc(&rep_alg);

    // 2. Error-bounds exactness & fixed-point carrier verification (1x -> 8x linear).
    let rep_eb = check_scaling(
        "slice_b1_error_bounds_fixed_exact",
        64,
        5,
        |n| {
            (0..n)
                .map(|i| Rat::new(Int::from((i as i64 % 64) + 1), Int::from(4)).unwrap())
                .collect::<Vec<_>>()
        },
        |vals| {
            let fixed = NumericCarrier::Fixed {
                int_bits: 8,
                frac_bits: 8,
                signed: true,
            };
            let mut hits = 0usize;
            for r in vals {
                if is_exact_const_in_carrier(r, fixed)
                    && is_exact_const_in_carrier(r, NumericCarrier::F64)
                {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    println!(
        "[slice_b1_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_eb.name,
        rep_eb.metric,
        rep_eb.work_ratio,
        rep_eb.work_small,
        rep_eb.work_large,
        rep_eb.bytes_ratio,
        rep_eb.bytes_small,
        rep_eb.bytes_large,
    );
    rep_eb.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_eb.work_ratio <= PREFERRED_RATIO);
    rep_eb.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Tensor / LinAlg batched matmul + einsum shape checking (1x -> 8x linear).
    let mut la_interner = Interner::new();
    let la_env = UnitCheckEnv::with_prelude(&mut la_interner).unwrap();
    let la_a = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::new(vec![
            ShapeAxis::unnamed(SizeExpr::from_usize(4)),
            ShapeAxis::unnamed(SizeExpr::from_usize(8)),
        ])
        .unwrap(),
    );
    let la_b = TensorType::plain(
        TensorCarrier::F64,
        TensorShape::new(vec![
            ShapeAxis::unnamed(SizeExpr::from_usize(8)),
            ShapeAxis::unnamed(SizeExpr::from_usize(4)),
        ])
        .unwrap(),
    );
    let la_spec = EinsumSpec::parse("ij,jk->ik", Span::synthetic()).unwrap();
    let rep_la = check_scaling(
        "slice_b1_tensor_linalg_einsum",
        64,
        5,
        |n| n,
        |&n| {
            let mut sum = 0usize;
            for _ in 0..n {
                let mut u1 = ShapeUnifier::new();
                let r1 = check_batched_matmul(
                    &mut u1,
                    &la_env,
                    &la_a,
                    &la_b,
                    StructuredMatrixKind::Dense,
                    StructuredMatrixKind::Dense,
                    &la_interner,
                    Span::synthetic(),
                )
                .unwrap();
                let mut u2 = ShapeUnifier::new();
                let r2 = check_einsum(
                    &mut u2,
                    &la_env,
                    &la_spec,
                    &[la_a.clone(), la_b.clone()],
                    &la_interner,
                    Span::synthetic(),
                )
                .unwrap();
                sum += r1.tensor.shape.rank() + r2.tensor.shape.rank();
            }
            black_box(sum)
        },
    )?;
    assert_linear_alloc(&rep_la);

    // 4. Unit-check dimensional expression checking (1x -> 8x linear).
    let mut u_interner = Interner::new();
    let mut u_env = UnitCheckEnv::with_prelude(&mut u_interner).unwrap();
    let u_meter = QuantityType::strict(
        NumericKind::F64,
        Unit::axis(u_env.prelude_ids().meter, None),
        UnitOrigin::Derived,
    );
    let u_ctx = UnitCheckContext::default();
    let rep_unit = check_scaling(
        "slice_b1_unit_check_dim_expr",
        64,
        5,
        |n| {
            let mut arena = UnitArena::new();
            let mut cur = arena.alloc(UnitExpr::Lit(u_meter.clone()), Span::synthetic());
            for _ in 0..n {
                let rhs = arena.alloc(UnitExpr::Lit(u_meter.clone()), Span::synthetic());
                cur = arena.alloc(
                    UnitExpr::Binary {
                        op: BinaryUnitOp::Add,
                        lhs: cur,
                        rhs,
                    },
                    Span::synthetic(),
                );
            }
            (arena, cur)
        },
        |(arena, cur)| {
            let out = check_unit_expr(
                &mut u_env,
                arena,
                &u_ctx,
                *cur,
                &UnitCheckMode::Synth,
                &mut u_interner,
            )
            .unwrap();
            black_box(out.ty.unit.is_some())
        },
    )?;
    assert_linear_alloc(&rep_unit);

    // 5. AD wiring scaling (1x -> 8x linear AST size).
    let mk_ad = |n: usize| {
        let mut s = String::with_capacity(n * 80 + 64);
        s.push_str("sq(x: f64) -> f64 = x * x;\n");
        for i in 0..n {
            let _ = writeln!(s, "f_{i}(x: f64) -> (f64, f64) = jvp(sq, x, 1.0);");
        }
        s
    };
    let rep_ad = check_scaling("slice_b1_ad_wire_ast", 16, 3, mk_ad, |src| {
        let mut interner = Interner::new();
        let (_p, _r, t) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
        black_box(t.diags.error_count())
    })?;
    assert_linear_alloc(&rep_ad);

    // 6. O(1) zero-allocation (`<= 1.5x`, `ExpectZero`, `0 -> 0 B`).
    let rep_o1 = check_scaling(
        "slice_b1_o1_dispatch_and_op_lookup_zero_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let op = ExactIntOp::from_name("isqrt").map_or(0, ExactIntOp::arity);
            let diag = StructuredMatrixKind::Diagonal {
                nonzero_proven: true,
            };
            let d = plan_dispatch(LinalgOpKind::Solve, StructuredMatrixKind::Spd, None, true);
            let c = closure_matmul(diag, diag);
            black_box(op + (d.algorithm as usize) + usize::from(c == diag) + (n & 1))
        },
    )?;
    println!(
        "[slice_b1_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_ratio,
        rep_o1.bytes_small,
        rep_o1.bytes_large,
    );
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 7. Fail-closed negative controls: quadratic work, unexpected allocation, non-sublinear.
    let quad = check_scaling(
        "slice_b1_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "slice_b1_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "slice_b1_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
