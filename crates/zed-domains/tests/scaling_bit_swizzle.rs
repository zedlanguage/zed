//! Hardware-PMU `1x -> 8x` scaling benchmarks and replay negative control for
//! Catalog Entry 10 (`zed_domains::injective::bit_swizzle`):
//! 1. `check_injective` over `N` independent 64-bit `BitSwizzle` checks (`<= 9.0x`,
//!    `WorkExpectation::Linear { min_ratio: 5.0 }`, `BytesExpectation::MustAllocate`).
//! 2. Fixed-width 64-bit stack-only `solve_gf2_stack` + `verify_gf2_inverse` (`O(1)`
//!    `<= 1.5x`, `BytesExpectation::ExpectZero` — strictly zero heap bytes!).
//! 3. Deliberate negative control proving a corrupted inverse mask fails replay.

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_domains::{
    CatalogEntry, Congruence, InjectivityOutcome, IntDomain, Interval, KeyDomain, KeyExpr,
    check_injective, solve_gf2_stack, swizzle_basis_masks, verify_gf2_inverse,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn invertible_64bit_basis(variant: usize) -> Vec<u64> {
    let shift = 1 + (variant % 15);
    let mut cols = Vec::with_capacity(64);
    for j in 0..64usize {
        let mut m = 1u64 << j;
        if j >= shift {
            m ^= 1u64 << (j - shift);
        }
        cols.push(m);
    }
    cols
}

#[test]
fn bit_swizzle_pmu_scaling_zero_alloc_solver_and_corrupted_replay_negative_control() -> TestRes {
    let base_dom = IntDomain::reduce(Interval::from_i64(0, i64::MAX), Congruence::top(), None)
        .ok_or("non-neg domain")?;

    // 1. `check_injective` over `N` independent 64-bit `BitSwizzle` checks (`1x -> 8x`).
    let rep_batch = check_scaling(
        "bit_swizzle_64bit_batch_check_injective",
        64,
        3,
        |n| {
            let dom = vec![KeyDomain::Int(base_dom.clone())];
            let exprs: Vec<KeyExpr> = (0..n)
                .map(|i| KeyExpr::BitSwizzle {
                    coord: 0,
                    width_bits: 64,
                    basis_masks: invertible_64bit_basis(i),
                    outer_affine: Some((Int::from(2u64).pow(64), Int::zero())),
                })
                .collect();
            (exprs, dom)
        },
        |(exprs, dom)| {
            let mut proven = 0usize;
            for expr in exprs {
                if let InjectivityOutcome::Proven(w) = check_injective(expr, dom)
                    && w.entry == CatalogEntry::BitSwizzleAffine
                {
                    proven += 1;
                }
            }
            black_box(proven)
        },
    )?;
    assert!(
        rep_batch.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.1}x",
        rep_batch.work_ratio,
        PREFERRED_RATIO
    );
    rep_batch.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_batch.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_batch.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "bytes ratio {:?} exceeded preferred {:.1}x",
        rep_batch.bytes_ratio,
        PREFERRED_RATIO
    );

    // 2. Single fixed-width 64-bit stack-only solver + replay verifier:
    //    O(1) w.r.t. outer collection size (`<= 1.5x`) and strictly `ExpectZero`!
    let rep_stack = check_scaling(
        "bit_swizzle_64bit_stack_solver_o1_zero_alloc",
        1_024,
        3,
        |n| {
            let mut table = Vec::with_capacity(n);
            let basis = invertible_64bit_basis(3);
            for _ in 0..n {
                table.push(basis.clone());
            }
            table
        },
        |table| {
            let basis = &table[table.len() - 1];
            let mut ok_count = 0u64;
            for _ in 0..16 {
                if let Ok(res) = solve_gf2_stack(64, black_box(basis))
                    && let Some(inv_slice) = res.inverse_slice()
                    && verify_gf2_inverse(64, basis, inv_slice)
                {
                    ok_count += 1;
                }
            }
            black_box(ok_count)
        },
    )?;
    rep_stack.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_stack.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Deliberate negative control: corrupted inverse basis fails certificate replay.
    let swiz = swizzle_basis_masks(3, 0, 3, 6).ok_or("Swizzle(3, 0, 3)")?;
    let solved = solve_gf2_stack(6, &swiz)?;
    let mut corrupted = solved.inverse_slice().ok_or("invertible")?.to_vec();
    corrupted[0] ^= 0b100;
    assert!(
        !verify_gf2_inverse(6, &swiz, &corrupted),
        "corrupted inverse basis must fail replay verification"
    );
    Ok(())
}
