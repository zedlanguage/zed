//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_domains::shapes` (`R6-02a/tensor-shape`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::{ShapeAxis, ShapeUnifier, SizeExpr, TensorShape, check_matmul_shapes};
use zed_intern::Interner;
use zed_num::Int;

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
fn shapes_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    // 1. Chained offset-union-find equalities `v_{i+1} == v_i + 1` + `v_0 == 3`: O((V+E) alpha(V)).
    let r_uf = check_scaling_allocating(
        "shapes_offset_uf_chain_128_to_1024",
        128,
        5,
        |n| {
            let mut u = ShapeUnifier::new();
            let vars: Vec<_> = (0..=n).map(|_| u.fresh_var()).collect();
            for i in 0..n {
                let _ = u.unify_size(
                    i,
                    &SizeExpr::var(vars[i + 1]),
                    &SizeExpr::var(vars[i]).add_expr(&SizeExpr::from_usize(1)),
                );
            }
            let _ = u.unify_size(0, &SizeExpr::var(vars[0]), &SizeExpr::from_usize(3));
            (u, vars)
        },
        |(u, vars)| {
            let sol = u.solve();
            let last = vars[vars.len() - 1];
            black_box(
                sol.ok()
                    .and_then(|s| s.resolved_const(&SizeExpr::var(last))),
            );
        },
    )?;
    print_report(&r_uf);
    assert_linear_alloc(&r_uf);

    // 2. Acyclic multi-variable affine constraints + matmul contraction chain: O((V+E) log V).
    let r_aff = check_scaling_allocating(
        "shapes_acyclic_affine_tree_64_to_512",
        64,
        5,
        |n| {
            (0..n)
                .map(|i| ((i % 7) + 2, (i % 5) + 3))
                .collect::<Vec<_>>()
        },
        |pairs| {
            let mut u = ShapeUnifier::new();
            let mut total_rank = 0usize;
            for (idx, &(a_c, b_c)) in pairs.iter().enumerate() {
                let va = u.fresh_var();
                let vb = u.fresh_var();
                let vc = u.fresh_var();
                let _ = u.unify_size(0, &SizeExpr::var(va), &SizeExpr::from_usize(a_c));
                let _ = u.unify_size(1, &SizeExpr::var(vb), &SizeExpr::from_usize(b_c));
                let _ = u.unify_size(
                    2,
                    &SizeExpr::var(va).add_expr(&SizeExpr::var(vb)),
                    &SizeExpr::var(vc),
                );
                let lhs = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::var(vc));
                let rhs =
                    TensorShape::matrix(SizeExpr::var(vc), SizeExpr::from_usize((idx % 4) + 1));
                if let Ok((out, _)) = check_matmul_shapes(&mut u, &lhs, &rhs) {
                    total_rank += out.rank();
                }
            }
            let sol = u.solve();
            black_box((total_rank, sol.is_ok()));
        },
    )?;
    print_report(&r_aff);
    assert_linear_alloc(&r_aff);

    // 3. Zero-allocation read-only solved shape queries (`ExpectZero`: 0 -> 0 B):
    let r_zero = check_scaling(
        "shapes_solved_lookup_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut u = ShapeUnifier::new();
            let mut vars = Vec::with_capacity(n);
            let syms: Vec<_> = ["n", "h", "w", "c"]
                .iter()
                .map(|s| interner.intern(s))
                .collect();
            for i in 0..n {
                let v = u.fresh_var();
                let _ = u.unify_size(0, &SizeExpr::var(v), &SizeExpr::from_usize((i % 16) + 1));
                vars.push(v);
            }
            let sol = u.solve().ok();
            let shape = TensorShape {
                axes: vec![
                    ShapeAxis::named(syms[0], SizeExpr::from_usize(8)),
                    ShapeAxis::named(syms[1], SizeExpr::from_usize(224)),
                    ShapeAxis::named(syms[2], SizeExpr::from_usize(224)),
                    ShapeAxis::named(syms[3], SizeExpr::from_usize(3)),
                ],
            };
            (sol, vars, shape, syms)
        },
        |(sol, vars, shape, syms)| {
            let mut acc = 0usize;
            if let Some(s) = sol {
                for (i, &v) in vars.iter().enumerate() {
                    if let Some(iv) = s.bounds(v)
                        && iv.as_singleton().is_some()
                    {
                        acc += 1;
                    }
                    if let Some(pos) = shape.axis_index_by_name(syms[i & 3]) {
                        acc += pos;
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
        "shapes_quadratic_negative_control",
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
        "shapes_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<Int> = (0..n).map(|i| Int::from(i as i64)).collect();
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
