//! Phase C hardware-PMU `1x -> 8x` scaling benchmarks for `zed-types`:
//! - Deeply nested single `TypeNode::Mu` sharing an identical display hint
//!   formatted via `format_type` (fixed from `O(N^2)` suffix probing to `O(N)`).
//! - Iterative `classify_lookup` over deep `TypeNode::Diff` chains (`O(N)`).
//! - `int_diff_is_empty` deduplicating `n` colliding negative congruences (`O(n log n)`).
//! - Negative controls proving both work-limit and allocation checks fail closed.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::int_set::int_diff_is_empty;
use zed_types::{LookupOutcome, MissAtomKind, TypeArena, classify_lookup, format_type};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear(report: &ScalingReport, expect_alloc: bool) {
    println!(
        "[PMU] {}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded {:.1}x: {report:?}",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work did not scale linearly: {report:?}",
        report.name
    );
    if expect_alloc {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
            "{} expected heap allocations: {report:?}",
            report.name
        );
        if let Some(br) = report.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} byte ratio {:.2}x exceeded {:.1}x",
                report.name,
                br,
                PREFERRED_RATIO
            );
        }
    } else {
        assert!(
            report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
            "{} allocated unexpectedly: {report:?}",
            report.name
        );
    }
}

#[test]
fn zed_types_phase_c_pmu_scaling_suite() -> Result<(), BenchError> {
    // 1. Deeply nested single `TypeNode::Mu` with identical display hint `Some("X")`:
    //    `mu X. #c((X, mu X_1. #c((X_1, ...))))` must format in O(N) work & bytes,
    //    NOT O(N^2) from restarting suffix probing at 1 at every nesting depth.
    let nested_mu_rep = check_scaling(
        "nested_single_mu_repeated_hint_format",
        128,
        5,
        |depth| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let sym_x = interner.intern("X");
            let tag = interner.intern("c");
            let v0 = arena.mu_var(0);
            let mut cur = arena.atom(interner.intern("leaf"));
            for _ in 0..depth {
                // `cur` is closed (`free_depth == 0`), so wrapping `(v0, cur)` in
                // `mu X. #c((X, cur))` builds a valid contractive `depth`-nested chain.
                let pair = arena.tuple([v0, cur]);
                let body = arena.atom_payload(tag, pair);
                let next_res = arena.mu(Some(sym_x), body);
                assert!(next_res.is_ok(), "expected valid contractive mu");
                if let Ok(next_mu) = next_res {
                    cur = next_mu;
                }
            }
            (interner, arena, cur)
        },
        |(interner, arena, root)| {
            let text = format_type(arena, interner, *root);
            assert!(text.starts_with("mu X. "));
            black_box(text);
        },
    )?;
    assert_linear(&nested_mu_rep, true);

    // 2. Iterative `classify_lookup` over a deep `TypeNode::Diff` chain (`256 -> 2,048`):
    //    must scale linearly without native recursion or arena-cloning noise.
    let lookup_rep = check_scaling_fresh(
        "classify_lookup_deep_diff_chain",
        256,
        5,
        |depth| {
            let mut arena = TypeArena::new();
            let mut ty = arena.array(arena.int_ty);
            for i in 1..=(depth as i64) {
                let excluded = arena.array_len(arena.int_ty, IntDomain::singleton(Int::from(i)));
                ty = arena.diff(ty, excluded);
            }
            let idx = arena.int_singleton(Int::zero());
            (arena, ty, idx)
        },
        |(mut arena, ty, idx)| {
            let res = classify_lookup(&mut arena, ty, idx);
            assert_eq!(
                res,
                LookupOutcome::Fallible {
                    val: arena.int_ty,
                    miss: MissAtomKind::OutOfBounds,
                }
            );
            black_box((arena, res))
        },
    )?;
    assert_linear(&lookup_rep, true);

    // 3. `int_diff_is_empty` with `n` colliding negative congruences meeting `0 mod 6`
    //    to duplicate `0 mod 12` classes plus `0 mod 9` (deduplication stays O(n log n)).
    let cong_rep = check_scaling(
        "int_diff_dedup_colliding_congruences",
        128,
        5,
        |n| {
            let pos0_opt = IntDomain::reduce(
                Interval::top(),
                Congruence::new(Int::from(6), Int::zero()),
                None,
            );
            assert!(pos0_opt.is_some());
            let pos = pos0_opt.into_iter().collect::<Vec<_>>();
            let mut neg = Vec::with_capacity(n + 1);
            let neg9_opt = IntDomain::reduce(
                Interval::top(),
                Congruence::new(Int::from(9), Int::zero()),
                None,
            );
            assert!(neg9_opt.is_some());
            if let Some(neg9) = neg9_opt {
                neg.push(neg9);
            }
            for i in 0..n {
                // Distinct negative congruences: half `0 mod 4`, half `0 mod 12`
                // on disjoint/identical spans, all meeting `0 mod 6` to `0 mod 12`.
                let m = if i % 2 == 0 { 4 } else { 12 };
                let lo = (i as i64) * 100;
                let d_opt = IntDomain::reduce(
                    Interval::from_i64(lo, lo + 50),
                    Congruence::new(Int::from(m), Int::zero()),
                    None,
                );
                assert!(d_opt.is_some());
                if let Some(d) = d_opt {
                    neg.push(d);
                }
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let res = int_diff_is_empty(pos, neg);
            assert_eq!(res, Ok(false));
            black_box(res)
        },
    )?;
    assert_linear(&cong_rep, true);

    // 4. Negative controls: work-limit and zero-allocation checks both fail closed.
    let quad_err = check_scaling(
        "types_phase_c_negative_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed, got {quad_err:?}"
    );

    let alloc_rep = check_scaling(
        "types_phase_c_negative_control_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u32> = (0..n as u32).collect();
            black_box(buf);
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on heap allocation"
    );

    Ok(())
}
