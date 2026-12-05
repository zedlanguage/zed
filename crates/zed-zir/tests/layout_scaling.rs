//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_zir::layout` (`R6-02a/layout-facet`: hierarchical combinators, Witness
//! Catalog certification, deep iterative mode traversal, and stack-only `0`-byte
//! GF(2) Gauss-Jordan / mask evaluation).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_zir::layout::{
    LayoutDim, LayoutMode, LayoutTransformKind, SwizzleSpec, ZirLayout, apply_gf2_masks,
    blocked_product, certify_layout, coalesce, flatten_leaves, remap_transpose,
    solve_layout_gf2_stack, tile,
};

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
fn zir_layout_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    // 1. Hierarchical layout combinators (`coalesce` + `tile` + `blocked_product` + `remap_transpose` + `certify_layout`):
    let r_comb = check_scaling_allocating(
        "zir_layout_combinators_and_cert_64_to_512",
        64,
        5,
        |n| {
            // Build n independent 2-mode tiles to exercise combinators linearly in `n`:
            let pairs: Vec<(ZirLayout, ZirLayout, ZirLayout)> = (0..n)
                .map(|i| {
                    let s0 = 4 + (i % 4) * 2;
                    let s1 = 4 + ((i + 1) % 4) * 2;
                    let base = ZirLayout::new(LayoutMode::tuple(vec![
                        LayoutMode::leaf(LayoutDim::from_usize(s0), LayoutDim::from_usize(1)),
                        LayoutMode::leaf(LayoutDim::from_usize(s1), LayoutDim::from_usize(s0)),
                    ]));
                    let grid = ZirLayout::new(LayoutMode::tuple(vec![
                        LayoutMode::leaf(LayoutDim::from_usize(2), LayoutDim::from_usize(1)),
                        LayoutMode::leaf(LayoutDim::from_usize(2), LayoutDim::from_usize(2)),
                    ]));
                    let single = ZirLayout::new(LayoutMode::tuple(vec![
                        LayoutMode::leaf(LayoutDim::from_usize(2), LayoutDim::from_usize(1)),
                        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(2)),
                    ]));
                    (base, grid, single)
                })
                .collect();
            pairs
        },
        |pairs| {
            let mut acc = 0usize;
            for (base, grid, single) in pairs {
                if let Ok(c) = coalesce(single)
                    && let Ok(t) = tile(base, &[LayoutDim::from_usize(2), LayoutDim::from_usize(2)])
                    && let Ok(bp) = blocked_product(base, grid)
                    && let Ok(tr) = remap_transpose(base, &[1, 0])
                    && let Ok(cert) =
                        certify_layout(&tr, LayoutTransformKind::AxisPermutation(vec![1, 0]))
                {
                    acc = acc.wrapping_add(
                        c.leaf_count()
                            + t.leaf_count()
                            + bp.leaf_count()
                            + usize::from(cert.is_affine()),
                    );
                }
            }
            black_box(acc);
        },
    )?;
    print_report(&r_comb);
    assert_linear_alloc(&r_comb);

    // 2. Deep iterative `LayoutMode` clone + equality + flatten (zero stack recursion):
    let r_deep = check_scaling_allocating(
        "zir_layout_deep_mode_iter_128_to_1024",
        128,
        5,
        |n| {
            let mut mode = LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::from_usize(1));
            for i in 0..n {
                mode = LayoutMode::tuple(vec![
                    mode,
                    LayoutMode::leaf(LayoutDim::from_usize(2), LayoutDim::from_usize(8 + i * 2)),
                ]);
            }
            mode
        },
        |mode| {
            let dup = mode.clone();
            let same = *mode == dup;
            let leaves = flatten_leaves(&dup);
            black_box((same, leaves.len()));
        },
    )?;
    print_report(&r_deep);
    assert_linear_alloc(&r_deep);

    // 3. Stack-only `0`-byte GF(2) Gauss-Jordan solve + mask evaluation (`ExpectZero`):
    let r_gf2_zero = check_scaling(
        "zir_layout_gf2_stack_zero_alloc_64_to_512",
        64,
        5,
        |n| {
            let spec = SwizzleSpec::new(3, 4, 3, 10).ok();
            let masks = spec.map(SwizzleSpec::basis_masks).unwrap_or_default();
            (n, masks)
        },
        |(n, masks)| {
            let mut acc = 0u64;
            for i in 0..*n {
                if let Ok(solved) = solve_layout_gf2_stack(10, masks) {
                    let y = apply_gf2_masks(i as u64, masks);
                    let x = apply_gf2_masks(y, &solved.inverse_cols[..10]);
                    acc ^= x.wrapping_add(u64::from(solved.rank));
                }
            }
            black_box(acc);
        },
    )?;
    print_report(&r_gf2_zero);
    assert!(
        r_gf2_zero
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "zero-alloc GF(2) work ratio {:.2}x fell below 4.0x",
        r_gf2_zero.work_ratio
    );
    assert!(
        r_gf2_zero.work_ratio <= PREFERRED_RATIO,
        "zero-alloc GF(2) work ratio {:.2}x exceeded preferred {:.1}x",
        r_gf2_zero.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        r_gf2_zero
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "stack-only GF(2) must allocate strictly 0 heap bytes: {} -> {}",
        r_gf2_zero.bytes_small,
        r_gf2_zero.bytes_large
    );

    // 4. Negative control: quadratic `O(n^2)` loop MUST be rejected by `check_scaling`:
    let quad_err = check_scaling(
        "zir_layout_negative_quadratic_64_to_512",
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
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );

    // 5. Negative control: unexpected allocation MUST fail `BytesExpectation::ExpectZero`:
    let alloc_rep = check_scaling_allocating(
        "zir_layout_negative_expect_zero_64_to_512",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..*n).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );

    Ok(())
}
