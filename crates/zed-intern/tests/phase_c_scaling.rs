//! Phase C hardware-PMU `1x -> 8x` scaling benchmarks for `zed-intern`:
//! - Adversarial LIFO boundary removals in `SpellingScope` proving augmented
//!   AVL `sub_min`/`sub_max` maintains exact bucket bounds in `O(n log n)` with
//!   zero heap allocations during scope exit (instead of `O(n^2)` boundary rescans).
//! - Tightened `min_sym..=max_sym` range pruning after exiting a high-ID scope.
//! - Negative controls proving both work-limit and zero-allocation checks fail closed.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::{SpellingIndex, SpellingScope, StringInterner, SymId, SymMap, SymSet};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn make_case_variants(n: usize) -> Vec<String> {
    (0..n as u32)
        .map(|mask| {
            let mut s = String::with_capacity(16);
            for bit in 0..16 {
                let base = b'a' + (bit as u8);
                let ch = if ((mask >> bit) & 1) != 0 {
                    base.to_ascii_uppercase()
                } else {
                    base
                };
                s.push(ch as char);
            }
            s
        })
        .collect()
}

fn assert_report(report: &ScalingReport, expect_alloc: bool, max_ratio: f64) {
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
        report.work_ratio < HARD_LIMIT_RATIO && report.work_ratio <= max_ratio,
        "{} work ratio {:.2}x exceeded ceiling {:.1}x: {report:?}",
        report.name,
        report.work_ratio,
        max_ratio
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

fn bench_dense_sym_map_and_set() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_dense_map_and_set",
        2_048,
        3,
        |n| (0..n as u32).map(SymId).collect::<Vec<_>>(),
        |ids| {
            let mut set = SymSet::new();
            let mut map = SymMap::new();
            for &id in ids {
                let _ = set.insert(id);
                let _ = map.insert(id, id.raw().wrapping_mul(3));
            }
            let mut acc = 0u64;
            for id in set.iter() {
                if let Some(&val) = map.get(id) {
                    acc = acc.wrapping_add(u64::from(val));
                }
            }
            black_box((set, map, acc))
        },
    )?;
    assert_report(&report, true, PREFERRED_RATIO);
    Ok(())
}

fn bench_sym_map_and_set_eq_sparse_tail_o1() -> Result<(), BenchError> {
    // C1-14: `SymMap::eq` and `SymSet::eq` iterate `O(min(len_a, len_b))` rather than
    // scanning cleared high-index tails (`O(max)`). Reverting `min` to `max` jumps ~8x.
    let report = check_scaling(
        "sym_map_and_set_eq_sparse_tail_o1",
        8_192,
        3,
        |n| {
            let mut sparse_map = SymMap::new();
            sparse_map.insert(SymId(0), 7u32);
            sparse_map.insert(SymId(n as u32), 99u32);
            assert_eq!(sparse_map.remove(SymId(n as u32)), Some(99u32));

            let mut compact_map = SymMap::new();
            compact_map.insert(SymId(0), 7u32);

            let mut sparse_set = SymSet::new();
            let _ = sparse_set.insert(SymId(0));
            let _ = sparse_set.insert(SymId(n as u32));
            assert!(sparse_set.remove(SymId(n as u32)));

            let mut compact_set = SymSet::new();
            let _ = compact_set.insert(SymId(0));

            (sparse_map, compact_map, sparse_set, compact_set)
        },
        |(sm, cm, ss, cs)| {
            let mut eq_count = 0usize;
            for _ in 0..4_096 {
                assert_eq!(sm, cm);
                assert_eq!(cm, sm);
                assert_eq!(ss, cs);
                assert_eq!(cs, ss);
                eq_count += 4;
            }
            black_box(eq_count)
        },
    )?;
    println!(
        "{}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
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
        report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_ok(),
        "C1-14 SymMap/SymSet sparse-tail equality must be O(1) (<= 1.5x): {report:?}"
    );
    assert!(
        report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "C1-14 SymMap/SymSet sparse-tail equality must allocate 0 bytes: {report:?}"
    );
    Ok(())
}

#[test]
fn zed_intern_phase_c_pmu_scaling_suite() -> Result<(), BenchError> {
    // 1. Adversarial LIFO boundary removal in a single colliding folded bucket:
    //    Inserting `n` case variants in ascending SymId order and exiting nested
    //    scopes LIFO removes `max_sym` on EVERY SINGLE removal. An O(k) rescan
    //    would blow up to Theta(n^2); AVL `sub_min`/`sub_max` stays O(n log n)
    //    with 0 heap allocations during teardown.
    let lifo_rep = check_scaling_fresh(
        "spelling_scope_lifo_boundary_removals",
        256,
        3,
        |n| {
            let names = make_case_variants(n);
            let mut interner = StringInterner::with_capacity(n, n * 16);
            let mut scope = SpellingScope::with_capacity(n, n * 16);
            for name in &names {
                let sym = interner.intern(name);
                scope.enter_scope();
                let _ = scope.bind(&interner, sym);
            }
            (interner, scope, n)
        },
        |(interner, mut scope, n)| {
            let mut exited = 0usize;
            for _ in 0..n {
                if scope.exit_scope(&interner) {
                    exited += 1;
                }
            }
            assert_eq!(exited, n);
            assert!(scope.is_empty());
            black_box((interner, scope, exited))
        },
    )?;
    // `O(n log n)` with log factor ~1.3x across 256 -> 2048 stays well under 10.5x hard cap.
    assert_report(&lifo_rep, false, HARD_LIMIT_RATIO);

    // 2. Tightened `max_sym` pruning after removing high-ID symbols from a single
    //    shared bucket: querying with a high-ID visible set skips the entire
    //    bucket in O(1) via `has_any_in_range(min_sym, max_sym)`.
    let prune_rep = check_scaling(
        "spelling_index_tightened_range_pruning",
        256,
        3,
        |n| {
            let names = make_case_variants(n + 2);
            let mut interner = StringInterner::with_capacity(n + 4, (n + 4) * 16);
            let mut index = SpellingIndex::with_capacity(n + 4, (n + 4) * 16);
            let mut low_syms = Vec::with_capacity(n);
            for name in &names[..n] {
                let sym = interner.intern(name);
                let _ = index.insert(&interner, sym);
                low_syms.push(sym);
            }
            let hi_a = interner.intern(&names[n]);
            let hi_b = interner.intern(&names[n + 1]);
            let _ = index.insert(&interner, hi_a);
            let _ = index.insert(&interner, hi_b);
            // Remove both high-ID symbols; bucket `max_sym` tightens back to `low_syms.last()`.
            assert!(index.remove(&interner, hi_a));
            assert!(index.remove(&interner, hi_b));

            // Visible set contains only `n` high-ID unrelated symbols above `max_sym`.
            let mut visible = SymSet::with_capacity(2 * n + 4);
            for i in 0..n {
                let sym = interner.intern(&format!("unrelated_hi_{i:06}"));
                let _ = visible.insert(sym);
            }
            let queries: Vec<String> = (0..n)
                .map(|i| {
                    if i % 2 == 0 {
                        "abcd_efgh_ijkl_mnop".to_owned()
                    } else {
                        "ab_cd_efgh_ijkl_mnop".to_owned()
                    }
                })
                .collect();
            (interner, index, visible, queries)
        },
        |(interner, index, visible, queries)| {
            let mut misses = 0usize;
            for q in queries {
                if index.nearest_in_scope(interner, q, visible).is_none() {
                    misses += 1;
                }
            }
            assert_eq!(misses, queries.len());
            black_box(misses);
        },
    )?;
    assert_report(&prune_rep, false, PREFERRED_RATIO);

    bench_dense_sym_map_and_set()?;
    bench_sym_map_and_set_eq_sparse_tail_o1()?;

    // 3. Negative controls: work-limit and zero-allocation checks both fail closed.
    let quad_err = check_scaling(
        "intern_phase_c_negative_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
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
        "intern_phase_c_negative_control_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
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
