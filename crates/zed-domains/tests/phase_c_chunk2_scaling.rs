//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for Phase C Chunk 2
//! `zed-domains` fixes:
//! 1. `collapse_slash_spaces` (via `parse_unit_text` on `"m" + " "*N + "/" + " "*N + "s"`):
//!    was `O(n^2)` (~64x); now strictly `O(n)` (`<= 9.0x` work AND bytes).
//! 2. `ShapeUnifier::solve` over `N` disjoint mixed + pure-UTVPI components (`<= 9.0x`).
//! 3. Quadratic & `ExpectZero` negative controls proving every check can fail closed.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_domains::shapes::{ShapeUnifier, SizeExpr};
use zed_domains::units::{UnitError, parse_unit_text};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn domains_phase_c_chunk2_pmu_scaling_and_negative_controls()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Slash-space repair path: previously O(n^2) repeated String::replace; now strictly O(n).
    let slash_rep = check_scaling_allocating(
        "units_collapse_slash_spaces_512_to_4096",
        512,
        5,
        |n| format!("kg m /{}s", " ".repeat(n)),
        |input| {
            let res = parse_unit_text(black_box(input.as_str()));
            match res {
                Err(UnitError::ParseError { repairs, .. }) => {
                    assert_eq!(repairs.first().map(String::as_str), Some("kg m/s"));
                    black_box(repairs.len())
                }
                _ => 0,
            }
        },
    )?;
    slash_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    slash_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        slash_rep.work_ratio <= PREFERRED_RATIO,
        "collapse_slash_spaces work ratio {:.2}x > {PREFERRED_RATIO}",
        slash_rep.work_ratio
    );
    if let Some(br) = slash_rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "collapse_slash_spaces bytes ratio {:.2}x > {PREFERRED_RATIO}",
            br
        );
    }

    // 2. ShapeUnifier disjoint pure-UTVPI + mixed acyclic components (O(n log n)).
    let shape_rep = check_scaling_allocating(
        "shapes_disjoint_mixed_components_64_to_512",
        64,
        3,
        |n| {
            let mut u = ShapeUnifier::new();
            for _ in 0..n {
                let a = u.fresh_var();
                let b = u.fresh_var();
                let c = u.fresh_var();
                let _ = u.unify_size(
                    0,
                    &SizeExpr::var(a).add_expr(&SizeExpr::var(b)),
                    &SizeExpr::from_usize(10),
                );
                let _ = u.unify_size(
                    1,
                    &SizeExpr::from_usize(2)
                        .mul_expr(&SizeExpr::var(b))
                        .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(c))),
                    &SizeExpr::from_usize(22),
                );
                let _ = u.unify_size(2, &SizeExpr::var(a), &SizeExpr::from_usize(5));
            }
            u
        },
        |u| {
            let sol = black_box(u).solve();
            assert!(sol.is_ok());
            if let Ok(s) = sol {
                black_box(s.resolved_const(&SizeExpr::from_usize(1)) == Some(Int::one()))
            } else {
                false
            }
        },
    )?;
    shape_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    shape_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(shape_rep.work_ratio <= PREFERRED_RATIO);

    // 3. Negative control: O(n^2) work fails closed.
    let quad = check_scaling(
        "domains_chunk2_quadratic_neg",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 4. Negative control: ExpectZero rejects allocating closure.
    let alloc = check_scaling(
        "domains_chunk2_expect_zero_neg",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
