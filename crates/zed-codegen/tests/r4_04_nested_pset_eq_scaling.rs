//! Hardware-PMU `1x -> 8x` scaling benchmark and correctness regressions for
//! `R4-04`: `word_surface_eq` compares keys ONLY when both operands are `PSet`,
//! avoiding `2^d` exponential blowup (`20,063.66x` at depth `2 -> 16`) on
//! independently constructed nested singleton sets.

#![expect(
    unsafe_code,
    reason = "directly benchmarks unsafe raw-Word RtHeap PSet/PMap word_surface_eq"
)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::rt_cmp::word_surface_eq;
use zed_rt::{RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

/// Builds a fresh nested singleton set `Set(Set(...Set(leaf)...))` of depth `d`.
///
/// # Safety
/// Returned `Word` is owned by `ctx.heap` and must be released with `dec_rc`.
unsafe fn build_nested_singleton_set(
    ctx: &mut RtContext,
    depth: usize,
    leaf: i64,
) -> Result<Word, Box<dyn Error>> {
    // SAFETY: Each intermediate set is released immediately after being wrapped by its parent.
    unsafe {
        let mut cur = Word::int(leaf);
        for _ in 0..depth {
            let next = ctx.heap.alloc_pset(&[cur])?;
            if !cur.is_scalar() {
                ctx.heap.dec_rc(cur)?;
            }
            cur = next;
        }
        Ok(cur)
    }
}

#[test]
fn r4_04_nested_singleton_pset_surface_eq_linear_depth_4_to_32() -> BenchRes {
    // SAFETY: All fixtures live in `ctx_s` / `ctx_l` for the benchmark and are released after.
    unsafe {
        let mut ctx_s = RtContext::new(256);
        let a_s = build_nested_singleton_set(&mut ctx_s, 4, 7)?;
        let b_s = build_nested_singleton_set(&mut ctx_s, 4, 7)?;
        let c_s = build_nested_singleton_set(&mut ctx_s, 4, 9)?;
        assert!(word_surface_eq(&ctx_s, a_s, b_s));
        assert!(!word_surface_eq(&ctx_s, a_s, c_s));

        // Self-map parity: `Set(1)` equals `Map((1, 1))`, not `Map((1, 2))`.
        let set_1 = ctx_s.heap.alloc_pset(&[Word::int(1)])?;
        let map_id = ctx_s.heap.alloc_pmap(&[(Word::int(1), Word::int(1))])?;
        let map_ne = ctx_s.heap.alloc_pmap(&[(Word::int(1), Word::int(2))])?;
        assert!(word_surface_eq(&ctx_s, set_1, map_id));
        assert!(!word_surface_eq(&ctx_s, set_1, map_ne));
        for w in [c_s, set_1, map_id, map_ne] {
            ctx_s.heap.dec_rc(w)?;
        }

        let mut ctx_l = RtContext::new(256);
        let a_l = build_nested_singleton_set(&mut ctx_l, 32, 7)?;
        let b_l = build_nested_singleton_set(&mut ctx_l, 32, 7)?;
        assert!(word_surface_eq(&ctx_l, a_l, b_l));

        let report = check_scaling(
            "r4_04_nested_singleton_pset_eq",
            4,
            5,
            |n| n == 4,
            |&is_small| {
                let (ctx, lhs, rhs) = if is_small {
                    (&ctx_s, a_s, b_s)
                } else {
                    (&ctx_l, a_l, b_l)
                };
                let mut acc = 0usize;
                for _ in 0..64 {
                    if word_surface_eq(ctx, black_box(lhs), black_box(rhs)) {
                        acc += 1;
                    }
                }
                assert_eq!(acc, 64);
                black_box(acc)
            },
        )?;
        assert_linear(&report, BytesExpectation::MustAllocate)?;

        ctx_s.heap.dec_rc(a_s)?;
        ctx_s.heap.dec_rc(b_s)?;
        ctx_l.heap.dec_rc(a_l)?;
        ctx_l.heap.dec_rc(b_l)?;
        assert_eq!(ctx_s.heap.live_objects(), 0);
        assert_eq!(ctx_l.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn r4_04_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r4_04_quad_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "r4_04_expect_zero_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
