//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_check::tensor` (`R6-02a/tensor-shape`: multi-axis tensor lowering,
//! affine `matmul` shape unification, finite level-unit contraction, and
//! zero-allocation read queries).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_check::tensor::{
    LevelUnitMap, ShapeAxis, ShapeUnifier, SizeExpr, SizeVarScope, TensorCarrier, TensorShape,
    TensorType, check_tensor_inv, check_tensor_matmul, lower_shape_dims, shape_to_morphism_type_id,
};
use zed_check::unit_check::{Unit, UnitCheckEnv};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn print_report(rep: &ScalingReport) {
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

fn assert_linear_alloc(rep: &ScalingReport) {
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!rep.above_preferred, "{} above preferred", rep.name);
}

#[test]
fn r6_tensor_shape_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    // 1. Multi-axis dependent shape lowering `[f64; d0: 2, d1: _, d2: k2 + 1, ...]` -> TensorShape + TypeId:
    let r_lower = check_scaling_allocating(
        "r6_tensor_multi_axis_lower_64_to_512",
        64,
        5,
        |n| {
            let mut src = String::with_capacity(n * 16 + 32);
            src.push_str("type Big = [f64; ");
            for i in 0..n {
                if i > 0 {
                    src.push_str(", ");
                }
                if i % 3 == 0 {
                    src.push_str(&format!("d{i}: {}", (i % 7) + 2));
                } else if i % 3 == 1 {
                    src.push_str(&format!("d{i}: _"));
                } else {
                    src.push_str(&format!("d{i}: k{i} + 1"));
                }
            }
            src.push_str("];");
            let mut int = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut int);
            let tid = match parsed.arena.decl(parsed.top_decls[0]) {
                Some(zed_syntax::ast::Decl::TypeAlias { ty, .. }) => *ty,
                _ => zed_syntax::ast::TypeId(0),
            };
            (parsed, int, tid)
        },
        |(parsed, int, tid)| {
            if let Some(dims) = parsed.arena.array_type_dims(*tid) {
                let mut unif = ShapeUnifier::new();
                let mut scope = SizeVarScope::new();
                if let Ok(shape) = lower_shape_dims(dims, &parsed.arena, int, &mut unif, &mut scope)
                {
                    let mut arena = TypeArena::new();
                    let f64_ty = arena.f64_ty;
                    let lowered = shape_to_morphism_type_id(&mut arena, &shape, f64_ty);
                    black_box((shape.rank(), lowered));
                }
            }
        },
    )?;
    print_report(&r_lower);
    assert_linear_alloc(&r_lower);

    // 2. Affine size unification over `n`-step `matmul` tensor contractions:
    let r_mm = check_scaling_allocating(
        "r6_tensor_affine_matmul_unify_64_to_512",
        64,
        5,
        |n| {
            let mut int = Interner::new();
            let env = UnitCheckEnv::with_prelude(&mut int).ok();
            (n, env, int)
        },
        |(n, env_opt, int)| {
            if let Some(env) = env_opt {
                let sp = Span::synthetic();
                let mut unif = ShapeUnifier::new();
                let vars: Vec<_> = (0..=*n).map(|_| unif.fresh_var()).collect();
                let mut cur = TensorType::plain(
                    TensorCarrier::F64,
                    TensorShape::matrix(SizeExpr::var(vars[0]), SizeExpr::var(vars[1])),
                );
                for i in 1..*n {
                    let next = TensorType::plain(
                        TensorCarrier::F64,
                        TensorShape::matrix(SizeExpr::var(vars[i]), SizeExpr::var(vars[i + 1])),
                    );
                    if let Ok(out) = check_tensor_matmul(&mut unif, env, &cur, &next, int, sp) {
                        cur = out;
                    }
                }
                let _ = unif.unify_size(0, &SizeExpr::var(vars[0]), &SizeExpr::from_usize(4));
                let _ = unif.unify_size(1, &SizeExpr::var(vars[*n]), &SizeExpr::from_usize(8));
                let sol = unif.solve();
                black_box((cur.shape.rank(), sol.is_ok()));
            }
        },
    )?;
    print_report(&r_mm);
    assert_linear_alloc(&r_mm);

    // 3. Compile-time-finite per-level unit map contraction (`inv` + `matmul`) over `k = 64 -> 512` keys:
    let r_lu = check_scaling_allocating(
        "r6_tensor_level_unit_contraction_64_to_512",
        64,
        5,
        |k| {
            let mut int = Interner::new();
            let mut env = UnitCheckEnv::with_prelude(&mut int).ok();
            let sp = Span::synthetic();
            let mat = env.as_mut().and_then(|e| {
                let row_strs: Vec<&str> = (0..k)
                    .map(|i| if i % 2 == 0 { "m" } else { "m/s" })
                    .collect();
                let col_strs: Vec<&str> = (0..k)
                    .map(|i| if i % 2 == 0 { "s" } else { "s^2" })
                    .collect();
                let rm = LevelUnitMap::from_unit_texts(e, &row_strs, None, Some(k), &mut int, sp)
                    .ok()?;
                let cm = LevelUnitMap::from_unit_texts(e, &col_strs, None, Some(k), &mut int, sp)
                    .ok()?;
                TensorType::with_units(
                    TensorCarrier::F64,
                    TensorShape::matrix(SizeExpr::from_usize(k), SizeExpr::from_usize(k)),
                    Unit::one(),
                    vec![Some(rm), Some(cm)],
                    sp,
                )
                .ok()
            });
            (env, int, mat)
        },
        |(env_opt, int, mat_opt)| {
            if let (Some(env), Some(mat)) = (env_opt, mat_opt) {
                let sp = Span::synthetic();
                let mut unif = ShapeUnifier::new();
                if let Ok(inv) = check_tensor_inv(&mut unif, env, mat, sp)
                    && let Ok(prod) = check_tensor_matmul(&mut unif, env, &inv, mat, int, sp)
                {
                    black_box(prod.level_units.len());
                }
            }
        },
    )?;
    print_report(&r_lu);
    assert_linear_alloc(&r_lu);

    // 4. Zero-allocation read-only level-unit / axis / carrier queries (`ExpectZero`: 0 -> 0 B):
    let r_zero = check_scaling(
        "r6_tensor_lookup_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let mut int = Interner::new();
            let mut env = UnitCheckEnv::with_prelude(&mut int).ok();
            let sp = Span::synthetic();
            let map = env.as_mut().and_then(|e| {
                let texts: Vec<&str> = (0..n).map(|i| if i % 2 == 0 { "m" } else { "s" }).collect();
                LevelUnitMap::from_unit_texts(e, &texts, None, Some(n), &mut int, sp).ok()
            });
            let syms: Vec<_> = ["n", "h", "w", "c"].iter().map(|s| int.intern(s)).collect();
            let shape = TensorShape {
                axes: vec![
                    ShapeAxis::named(syms[0], SizeExpr::from_usize(1)),
                    ShapeAxis::named(syms[1], SizeExpr::from_usize(224)),
                    ShapeAxis::named(syms[2], SizeExpr::from_usize(224)),
                    ShapeAxis::named(syms[3], SizeExpr::from_usize(3)),
                ],
            };
            (n, map, shape, syms)
        },
        |(n, map_opt, shape, syms)| {
            let mut acc = 0usize;
            if let Some(map) = map_opt {
                for i in 0..*n {
                    if map.unit_at(i).is_some() {
                        acc += 1;
                    }
                    if let Some(pos) = shape.axis_index_by_name(syms[i & 3]) {
                        acc += pos;
                    }
                    if TensorCarrier::Quat.supports_inv_solve()
                        && !TensorCarrier::Oct.supports_inv_solve()
                    {
                        acc += 1;
                    }
                }
            }
            black_box(acc);
        },
    )?;
    print_report(&r_zero);
    assert!(
        r_zero
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(r_zero.work_ratio <= PREFERRED_RATIO);
    assert!(r_zero.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // Negative control 1: quadratic O(n^2) work must fail WorkLimitExceeded.
    let quad_err = check_scaling(
        "r6_tensor_quadratic_negative_control",
        64,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b).wrapping_add(1));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected: {quad_err:?}"
    );
    println!("quadratic negative control rejected as expected: {quad_err:?}");

    // Negative control 2: ExpectZero must reject an allocating closure.
    let alloc_rep = check_scaling_allocating(
        "r6_tensor_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero negative control must reject heap allocations"
    );
    println!("ExpectZero negative control rejected as expected");
    Ok(())
}
