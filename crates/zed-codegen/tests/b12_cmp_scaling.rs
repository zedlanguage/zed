//! Hardware-PMU `1x -> 8x` scaling benchmarks for `word_surface_eq` on `PMap`
//! (`1024 -> 8192` distinct keys) and shared tuple DAGs (`depth 2 -> 16`) for
//! both `word_surface_eq` and `word_ieee_order`, plus negative controls.

#![expect(
    unsafe_code,
    reason = "directly benchmarks unsafe raw-Word RtHeap equality and ordering"
)]

use std::cmp::Ordering;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::rt_cmp::{word_ieee_order, word_surface_eq};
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

/// Builds a shared DAG tuple chain `t_0 = leaf`, `t_{k+1} = (t_k, t_k)`.
///
/// # Safety
/// Returned `Word` is owned by `ctx.heap` and must be released with `dec_rc`.
unsafe fn build_shared_chain(
    ctx: &mut RtContext,
    leaf: Word,
    depth: usize,
) -> Result<Word, Box<dyn Error>> {
    // SAFETY: Intermediate nodes are released after being wrapped by their parent.
    unsafe {
        let mut cur = leaf;
        for _ in 0..depth {
            let next = ctx.heap.alloc_tuple(&[cur, cur])?;
            if !cur.is_scalar() {
                ctx.heap.dec_rc(cur)?;
            }
            cur = next;
        }
        Ok(cur)
    }
}

/// Allocates a `PMap` with `n` distinct `Int` key-value pairs `(i, i * 3 + 1)`.
///
/// # Safety
/// Returned `Word` is owned by `ctx.heap` and must be released with `dec_rc`.
unsafe fn build_int_pmap(ctx: &mut RtContext, n: usize) -> Result<Word, Box<dyn Error>> {
    let entries: Vec<(Word, Word)> = (0..n as i64)
        .map(|i| (Word::int(i), Word::int(i * 3 + 1)))
        .collect();
    // SAFETY: Scalar entries require no RC transfer; returned `PMap` lives in `ctx.heap`.
    Ok(unsafe { ctx.heap.alloc_pmap(&entries)? })
}

fn bench_pmap_eq_linear_1024_to_8192() -> BenchRes {
    // SAFETY: Pre-built fixtures live in `ctx_s` / `ctx_l` for the benchmark and are released after.
    unsafe {
        let mut ctx_s = RtContext::new(256);
        let a_s = build_int_pmap(&mut ctx_s, 1024)?;
        let b_s = build_int_pmap(&mut ctx_s, 1024)?;
        assert!(word_surface_eq(&ctx_s, a_s, b_s));

        let mut ctx_l = RtContext::new(256);
        let a_l = build_int_pmap(&mut ctx_l, 8192)?;
        let b_l = build_int_pmap(&mut ctx_l, 8192)?;
        assert!(word_surface_eq(&ctx_l, a_l, b_l));

        let report = check_scaling(
            "b12_pmap_eq_1024_to_8192",
            1024,
            5,
            |n| n == 1024,
            |&is_small| {
                let (ctx, lhs, rhs) = if is_small {
                    (&ctx_s, a_s, b_s)
                } else {
                    (&ctx_l, a_l, b_l)
                };
                let mut acc = 0usize;
                for _ in 0..8 {
                    if word_surface_eq(ctx, black_box(lhs), black_box(rhs)) {
                        acc += 1;
                    }
                }
                assert_eq!(acc, 8);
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

fn bench_shared_tuple_eq_and_order_linear_depth_64_to_512() -> BenchRes {
    // SAFETY: Pre-built shared DAG tuples live in `ctx_s` / `ctx_l` and are released after.
    unsafe {
        let mut ctx_s = RtContext::new(256);
        let a_s = build_shared_chain(&mut ctx_s, Word::int(1), 64)?;
        let b_s = build_shared_chain(&mut ctx_s, Word::int(1), 64)?;

        let mut ctx_l = RtContext::new(256);
        let a_l = build_shared_chain(&mut ctx_l, Word::int(1), 512)?;
        let b_l = build_shared_chain(&mut ctx_l, Word::int(1), 512)?;

        let eq_report = check_scaling(
            "b12_shared_tuple_eq_64_to_512",
            64,
            5,
            |n| n == 64,
            |&is_small| {
                let (ctx, lhs, rhs) = if is_small {
                    (&ctx_s, a_s, b_s)
                } else {
                    (&ctx_l, a_l, b_l)
                };
                let mut acc = 0usize;
                for _ in 0..8 {
                    if word_surface_eq(ctx, black_box(lhs), black_box(rhs)) {
                        acc += 1;
                    }
                }
                assert_eq!(acc, 8);
                black_box(acc)
            },
        )?;
        assert_linear(&eq_report, BytesExpectation::MustAllocate)?;

        let ord_report = check_scaling(
            "b12_shared_tuple_order_64_to_512",
            64,
            5,
            |n| n == 64,
            |&is_small| {
                let (ctx, lhs, rhs) = if is_small {
                    (&ctx_s, a_s, b_s)
                } else {
                    (&ctx_l, a_l, b_l)
                };
                let mut acc = 0usize;
                for _ in 0..8 {
                    if word_ieee_order(ctx, black_box(lhs), black_box(rhs))
                        == Some(Some(Ordering::Equal))
                    {
                        acc += 1;
                    }
                }
                assert_eq!(acc, 8);
                black_box(acc)
            },
        )?;
        assert_linear(&ord_report, BytesExpectation::MustAllocate)?;

        ctx_s.heap.dec_rc(a_s)?;
        ctx_s.heap.dec_rc(b_s)?;
        ctx_l.heap.dec_rc(a_l)?;
        ctx_l.heap.dec_rc(b_l)?;
        assert_eq!(ctx_s.heap.live_objects(), 0);
        assert_eq!(ctx_l.heap.live_objects(), 0);
    }
    Ok(())
}

fn bench_cmp_scaling_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "b12_quad_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "b12_expect_zero_neg_ctrl",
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

#[test]
fn b12_cmp_pmu_scaling_and_negative_controls() -> BenchRes {
    bench_pmap_eq_linear_1024_to_8192()?;
    bench_shared_tuple_eq_and_order_linear_depth_64_to_512()?;
    bench_cmp_scaling_negative_controls()
}
