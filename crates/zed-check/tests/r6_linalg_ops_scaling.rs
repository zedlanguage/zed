//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R6-02a/linalg-ops`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `r6_linalg_ast_check_64_to_512`: iterative `O(|AST|)` `check_ast_linalg`
//!    over `matmul`, `transpose`, `solve`, `inv`, `cross7`, and `einsum`
//!    (`<= 9.0x` work & bytes, `MustAllocate`).
//! 2. `r6_linalg_einsum_and_batched_matmul_64_to_512`: `O((V + E) log V)` shape
//!    and unit checking over `n` batched contractions (`<= 9.0x` work & bytes,
//!    `MustAllocate`).
//! 3. `r6_linalg_dispatch_and_closure_zero_alloc_1024_to_8192`: `O(1)`
//!    `plan_dispatch`, `closure_matmul`, `closure_add`, `closure_transpose`, and
//!    `closure_inv` (`<= 9.0x` work over `8x` ops, **`ExpectZero` `0 -> 0 B`**).
//! 4. Quadratic & `ExpectZero` allocating negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_check::linalg::{
    EinsumSpec, LinalgOpKind, StructuredMatrixKind, check_ast_linalg, check_batched_matmul,
    check_einsum, closure_add, closure_inv, closure_matmul, closure_transpose, plan_dispatch,
};
use zed_check::tensor::{
    ShapeAxis, ShapeUnifier, SizeExpr, TensorCarrier, TensorShape, TensorType,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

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

fn build_linalg_program(n: usize) -> String {
    let mut src = String::with_capacity(n * 210 + 256);
    src.push_str(
        "bench_la(a: [f64; m, k], b: [f64; k, p], s: Spd, q: Orthogonal, u: [f64; 7], v: [f64; 7], r: [f64; 3]) -> f64 = {\n",
    );
    for i in 0..n {
        let _ = writeln!(
            src,
            "    local c_{i} = matmul(a, b);\n    local t_{i} = transpose(c_{i});\n    local x_{i} = solve(q, r);\n    local y_{i} = inv(s);\n    local w_{i} = cross7(u, v);\n    local e_{i} = einsum(\"ij,jk->ik\", a, b);"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    norm2(w_{last})\n}};\n");
    src
}

fn build_einsum_pairs(n: usize) -> Vec<[TensorType; 2]> {
    let mut seed = ShapeUnifier::new();
    let mut pairs = Vec::with_capacity(n);
    for _ in 0..n {
        let b1 = seed.fresh_var();
        let b2 = seed.fresh_var();
        let m = seed.fresh_var();
        let k1 = seed.fresh_var();
        let k2 = seed.fresh_var();
        let p = seed.fresh_var();
        let lhs = TensorType::plain(
            TensorCarrier::F64,
            TensorShape {
                axes: vec![
                    ShapeAxis::unnamed(SizeExpr::var(b1)),
                    ShapeAxis::unnamed(SizeExpr::var(m)),
                    ShapeAxis::unnamed(SizeExpr::var(k1)),
                ],
            },
        );
        let rhs = TensorType::plain(
            TensorCarrier::F64,
            TensorShape {
                axes: vec![
                    ShapeAxis::unnamed(SizeExpr::var(b2)),
                    ShapeAxis::unnamed(SizeExpr::var(k2)),
                    ShapeAxis::unnamed(SizeExpr::var(p)),
                ],
            },
        );
        pairs.push([lhs, rhs]);
    }
    pairs
}

#[test]
fn r6_linalg_ops_pmu_scaling_and_negative_controls() -> TestRes {
    let sp = Span::synthetic();
    let mut base_int = Interner::new();
    let base_env = UnitCheckEnv::with_prelude(&mut base_int)?;

    // 1. Iterative `O(|AST|)` `check_ast_linalg` (64 -> 512, MustAllocate).
    let rep_ast = check_scaling_allocating(
        "r6_linalg_ast_check_64_to_512",
        64,
        5,
        |n| {
            let src = build_linalg_program(n);
            let mut int = base_int.clone();
            let parsed = parse_module(FileId(1), &src, &mut int);
            assert!(parsed.errors.is_empty(), "bench program must parse cleanly");
            (
                parsed.arena,
                parsed.top_decls,
                RefCell::new((base_env.clone(), int)),
            )
        },
        |(arena, top_decls, cell)| {
            let mut guard = cell.borrow_mut();
            let (env, int) = &mut *guard;
            let report = check_ast_linalg(env, arena, top_decls, int);
            assert!(report.diagnostics.is_empty());
            black_box(report.checked_calls);
        },
    )?;
    log_report(&rep_ast);
    assert_linear_alloc(&rep_ast);

    // 2. `O((V + E) log V)` symbolic `check_einsum` + `check_batched_matmul` + `unifier.solve()`
    //    (64 -> 512, MustAllocate, zero operand cloning inside the measured closure).
    let spec = EinsumSpec::parse("bij,bjk->bik", sp).map_err(|d| d.headline)?;
    let rep_ein = check_scaling_allocating(
        "r6_linalg_einsum_and_batched_matmul_64_to_512",
        64,
        5,
        build_einsum_pairs,
        |pairs| {
            let mut unifier = ShapeUnifier::new();
            for _ in 0..(pairs.len() * 6) {
                let _ = unifier.fresh_var();
            }
            let mut total_rank = 0usize;
            for pair in pairs {
                if let Ok(r1) = check_batched_matmul(
                    &mut unifier,
                    &base_env,
                    &pair[0],
                    &pair[1],
                    StructuredMatrixKind::Dense,
                    StructuredMatrixKind::Dense,
                    &base_int,
                    sp,
                ) {
                    total_rank += r1.tensor.shape.rank();
                }
                if let Ok(r2) = check_einsum(
                    &mut unifier,
                    &base_env,
                    &spec,
                    pair.as_slice(),
                    &base_int,
                    sp,
                ) {
                    total_rank += r2.tensor.shape.rank();
                }
            }
            assert!(
                unifier.solve().is_ok(),
                "symbolic batch contractions must solve"
            );
            black_box(total_rank);
        },
    )?;
    log_report(&rep_ein);
    assert_linear_alloc(&rep_ein);

    // 3. `O(1)` zero-allocation structured dispatch & closure table (1,024 -> 8,192, ExpectZero).
    let kinds = [
        StructuredMatrixKind::Dense,
        StructuredMatrixKind::Diagonal {
            nonzero_proven: true,
        },
        StructuredMatrixKind::UpperTriangular {
            unit_diag: false,
            nonzero_diag: true,
        },
        StructuredMatrixKind::LowerTriangular {
            unit_diag: true,
            nonzero_diag: true,
        },
        StructuredMatrixKind::Symmetric,
        StructuredMatrixKind::Hermitian,
        StructuredMatrixKind::Orthogonal,
        StructuredMatrixKind::Unitary,
        StructuredMatrixKind::Banded {
            lower_bw: 2,
            upper_bw: 1,
        },
        StructuredMatrixKind::Spd,
    ];
    let ops = [
        LinalgOpKind::Solve,
        LinalgOpKind::Inv,
        LinalgOpKind::Matmul,
        LinalgOpKind::Matvec,
        LinalgOpKind::Cholesky,
        LinalgOpKind::Transpose,
        LinalgOpKind::Det,
        LinalgOpKind::Trace,
    ];
    let rep_zero = check_scaling(
        "r6_linalg_dispatch_and_closure_zero_alloc_1024_to_8192",
        1_024,
        7,
        |n| {
            let mut items = Vec::with_capacity(n);
            for i in 0..n {
                items.push((
                    ops[i % ops.len()],
                    kinds[i % kinds.len()],
                    kinds[(i * 7 + 3) % kinds.len()],
                    (i & 1) == 0,
                ));
            }
            items
        },
        |items| {
            let mut acc = 0usize;
            for &(op, a, b, verified) in items {
                let p = plan_dispatch(op, a, Some(b), verified);
                let cm = closure_matmul(a, b);
                let ca = closure_add(a, b);
                let ct = closure_transpose(a);
                let ci = closure_inv(b);
                acc = acc
                    .wrapping_add(p.algorithm as usize)
                    .wrapping_add(cm.as_str().len())
                    .wrapping_add(ca.as_str().len())
                    .wrapping_add(ct.as_str().len())
                    .wrapping_add(ci.as_str().len());
            }
            black_box(acc);
        },
    )?;
    log_report(&rep_zero);
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO);
    assert!(
        rep_zero
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep_zero.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // 4. Negative controls: quadratic work must fail with `WorkLimitExceeded`,
    //    and allocating inside `ExpectZero` must fail with `UnexpectedAllocation`.
    let neg_quad = check_scaling(
        "r6_linalg_neg_quadratic_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) & 7);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "r6_linalg_neg_alloc_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero"
    );
    Ok(())
}
