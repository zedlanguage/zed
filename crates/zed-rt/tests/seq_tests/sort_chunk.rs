//! Sort-pruning, Sort Stability Theorem, `chunkBy`, OOM, and stress tests.

use zed_rt::{OrderTag, PamBudget, Seq, SortStrategy, StdOrd, SumI64};

use crate::{KeyedRow, NonCommMonoid, lcg};

#[test]
fn sort_pruning_fast_paths_perceus_reverse_and_sort_stability() {
    let mut budget = PamBudget::new();
    // 1. O(1) ElideNoOp: 0 allocations and 0 comparisons!
    let strict_asc: Seq<i64, NonCommMonoid> = Seq::from_vec_checked_by_budgeted(
        vec![1, 3, 5, 7, 9],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut budget),
    )
    .unwrap();
    let allocs_before = budget.stats().total_allocs;
    let mut cmps = 0usize;
    let (elided, strat) = strict_asc
        .sort_with_known_order_report(
            OrderTag::Ascending,
            |a, b| {
                cmps += 1;
                Ok(a.cmp(b))
            },
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(strat, SortStrategy::ElideNoOp);
    assert_eq!(cmps, 0);
    assert_eq!(budget.stats().total_allocs, allocs_before);
    assert_eq!(elided.order(), OrderTag::StrictlyAscending);

    // 2. O(n) ReverseStrict on unique tree: 0 allocations, 0 comparisons, exact non-comm refresh!
    let reuses_before = budget.stats().total_reuses;
    let (rev_strict, strat) = elided
        .sort_with_known_order_report(
            OrderTag::Descending,
            |a, b| {
                cmps += 1;
                Ok(a.cmp(b))
            },
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(strat, SortStrategy::ReverseStrict);
    assert_eq!(cmps, 0);
    assert_eq!(budget.stats().total_allocs, allocs_before);
    assert!(budget.stats().total_reuses >= reuses_before + 5);
    assert_eq!(rev_strict.order(), OrderTag::StrictlyDescending);
    assert_eq!(rev_strict.to_vec(), vec![9, 7, 5, 3, 1]);
    assert_eq!(rev_strict.summary(), vec![9, 7, 5, 3, 1]);
    assert_eq!(rev_strict.check_invariants_with_order(&StdOrd), Ok(()));

    // Shared reverse leaves original snapshot untouched!
    let snap = rev_strict.share().unwrap();
    let rev_shared = rev_strict.reverse_budgeted(&mut Some(&mut budget)).unwrap();
    assert_eq!(snap.to_vec(), vec![9, 7, 5, 3, 1]);
    assert_eq!(snap.summary(), vec![9, 7, 5, 3, 1]);
    assert_eq!(rev_shared.to_vec(), vec![1, 3, 5, 7, 9]);
    assert_eq!(rev_shared.summary(), vec![1, 3, 5, 7, 9]);
    snap.drop_budgeted(&mut budget);
    rev_shared.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    // 3. O(n) ReverseStableRuns: equal-key runs MUST preserve original relative order!
    let tie_rows = vec![
        KeyedRow {
            key: 3,
            orig_rank: 0,
        },
        KeyedRow {
            key: 3,
            orig_rank: 1,
        },
        KeyedRow {
            key: 2,
            orig_rank: 2,
        },
        KeyedRow {
            key: 2,
            orig_rank: 3,
        },
        KeyedRow {
            key: 2,
            orig_rank: 4,
        },
        KeyedRow {
            key: 1,
            orig_rank: 5,
        },
    ];
    let desc_ties = Seq::<KeyedRow>::from_vec_with_trusted_order(
        tie_rows,
        OrderTag::KeyOrdered {
            key_id: 11,
            ascending: false,
            strict: false,
        },
    )
    .unwrap();
    let (asc_ties, strat) = desc_ties
        .sort_by_key_report(11, true, |r| r.key, &mut None)
        .unwrap();
    assert_eq!(strat, SortStrategy::ReverseStableRuns);
    assert_eq!(
        asc_ties.order(),
        OrderTag::KeyOrdered {
            key_id: 11,
            ascending: true,
            strict: false,
        }
    );
    assert_eq!(
        asc_ties
            .iter()
            .map(|r| (r.key, r.orig_rank))
            .collect::<Vec<_>>(),
        vec![(1, 5), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1)]
    );

    // 4. Differential stability test across 40 pseudo-random inputs with heavy ties
    let mut rng = 0x5EED_CAFE_1234_5678u64;
    for case in 0..40 {
        let len = (lcg(&mut rng) % 120) as usize;
        let rows: Vec<KeyedRow> = (0..len)
            .map(|orig_rank| KeyedRow {
                key: (lcg(&mut rng) % 9) as i64 - 4,
                orig_rank,
            })
            .collect();
        let ascending = case % 2 == 0;
        let mut expected = rows.clone();
        expected.sort_by(|a, b| {
            let o = a.key.cmp(&b.key);
            if ascending { o } else { o.reverse() }
        });
        let seq = Seq::<KeyedRow>::from_vec(rows).unwrap();
        let mut key_calls = 0usize;
        let sorted = seq
            .sort_by_key(77, ascending, |r| {
                key_calls += 1;
                r.key
            })
            .unwrap();
        if len > 1 {
            assert_eq!(
                key_calls, len,
                "sort_by_key must call key_fn once per element"
            );
        }
        assert_eq!(sorted.to_vec(), expected);
        assert_eq!(sorted.check_invariants(), Ok(()));

        // Re-sorting with same key_id and direction MUST elide in O(1) with 0 key_fn calls!
        let mut zero_calls = 0usize;
        let (re_sorted, strat2) = sorted
            .sort_by_key_report(
                77,
                ascending,
                |r| {
                    zero_calls += 1;
                    r.key
                },
                &mut None,
            )
            .unwrap();
        assert_eq!(strat2, SortStrategy::ElideNoOp);
        assert_eq!(zero_calls, 0);
        assert_eq!(re_sorted.to_vec(), expected);
    }

    // sort_asc, sort_desc, sort_by, singleton & empty sort fast paths
    let nums = Seq::<i64>::from_vec(vec![5, 4, 3, 2, 1, 3, 2]).unwrap();
    let s_asc = nums.sort_asc().unwrap();
    assert_eq!(s_asc.to_vec(), vec![1, 2, 2, 3, 3, 4, 5]);
    assert_eq!(s_asc.order(), OrderTag::Ascending);
    let s_desc = s_asc.sort_desc().unwrap();
    assert_eq!(s_desc.to_vec(), vec![5, 4, 3, 3, 2, 2, 1]);
    assert_eq!(s_desc.order(), OrderTag::Descending);

    let s_custom = s_desc.sort_by(|a, b| (a % 3).cmp(&(b % 3))).unwrap();
    assert_eq!(s_custom.order(), OrderTag::Unordered);
    assert_eq!(s_custom.to_vec(), vec![3, 3, 4, 1, 5, 2, 2]);

    let s_one = Seq::<i64>::singleton(9)
        .unwrap()
        .sort_with_known_order(OrderTag::StrictlyAscending, Ord::cmp)
        .unwrap();
    assert_eq!(s_one.order(), OrderTag::StrictlyAscending);
    assert_eq!(
        s_one.reverse().unwrap().order(),
        OrderTag::StrictlyDescending
    );
    assert_eq!(
        Seq::<i64>::singleton(9)
            .unwrap()
            .sort_by(|a, b| a.cmp(b))
            .unwrap()
            .to_vec(),
        vec![9]
    );
}

#[test]
fn chunk_by_borrowed_owned_perceus_and_edge_cases() {
    let mut budget = PamBudget::new();
    // Empty -> 0 chunks
    let empty = Seq::<i64>::new();
    assert!(empty.chunk_by(|v| *v).unwrap().is_empty());
    assert!(empty.into_chunk_by(|v| *v).unwrap().is_empty());

    // Single run covering all elements -> 0 extra node allocations on into_chunk_by!
    let single_run =
        Seq::<i64, SumI64>::from_vec_budgeted(vec![5, 5, 5, 5, 5, 5, 5, 5], &mut Some(&mut budget))
            .unwrap();
    let allocs_before = budget.stats().total_allocs;
    let chunks = single_run
        .into_chunk_by_budgeted(|v| *v, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(budget.stats().total_allocs, allocs_before);
    assert_eq!(chunks.len(), 1);
    assert_eq!(chunks[0].key, 5);
    assert_eq!(chunks[0].start_rank, 0);
    assert_eq!(chunks[0].len(), 8);
    assert!(!chunks[0].is_empty());
    assert_eq!(chunks[0].end_rank(), 8);
    assert_eq!(chunks[0].elements.summary(), 40);
    let shared_chunk = chunks[0].share().unwrap();
    assert_eq!(shared_chunk.elements.to_vec(), vec![5; 8]);
    shared_chunk.drop_budgeted(&mut budget);
    for c in chunks {
        c.drop_budgeted(&mut budget);
    }
    assert_eq!(budget.stats().live_nodes, 0);

    // Non-adjacent duplicate keys remain distinct contiguous runs with exact source ranks
    let data = vec![
        (1, "a"),
        (1, "b"),
        (2, "c"),
        (1, "d"),
        (3, "e"),
        (3, "f"),
        (3, "g"),
        (4, "h"),
    ];
    let seq = Seq::<(i32, &str)>::from_vec_budgeted(data.clone(), &mut Some(&mut budget)).unwrap();
    let borrowed = seq
        .chunk_by_budgeted(|(k, _)| *k, &mut Some(&mut budget))
        .unwrap();
    let as_seq = Seq::<(i32, &str)>::from_vec(data.clone())
        .unwrap()
        .chunk_by_as_seq(|(k, _)| *k)
        .unwrap();
    assert_eq!(as_seq.len(), 5);
    assert_eq!(borrowed.len(), 5);
    let owned = seq
        .into_chunk_by_budgeted(|(k, _)| *k, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(owned.len(), 5);

    type ExpectedRun = (i32, u64, Vec<(i32, &'static str)>);
    let expected_runs: Vec<ExpectedRun> = vec![
        (1, 0, vec![(1, "a"), (1, "b")]),
        (2, 2, vec![(2, "c")]),
        (1, 3, vec![(1, "d")]),
        (3, 4, vec![(3, "e"), (3, "f"), (3, "g")]),
        (4, 7, vec![(4, "h")]),
    ];
    for (i, (ek, er, ev)) in expected_runs.iter().enumerate() {
        for c in [&borrowed[i], &owned[i]] {
            assert_eq!(c.key, *ek);
            assert_eq!(c.start_rank, *er);
            assert_eq!(c.elements.to_vec(), *ev);
            assert_eq!(c.elements.check_invariants(), Ok(()));
        }
    }
    for c in borrowed {
        c.drop_budgeted(&mut budget);
    }
    for c in owned {
        c.drop_budgeted(&mut budget);
    }
    assert_eq!(budget.stats().live_nodes, 0);

    // All-distinct runs (r == n)
    let distinct = Seq::<i64>::from_vec((0..64).collect()).unwrap();
    let one_each = distinct.into_chunk_by(|v| *v).unwrap();
    assert_eq!(one_each.len(), 64);
    for (i, c) in one_each.iter().enumerate() {
        assert_eq!(c.start_rank, i as u64);
        assert_eq!(c.len(), 1);
        assert_eq!(c.elements.to_vec(), vec![i as i64]);
    }
}

#[test]
fn oom_budget_sweep_and_deep_iterative_stress() {
    // 1. OOM sweep on borrowed/owned slice, reverse (partially shared!), sort, chunk_by
    let base_data: Vec<i64> = (0..32).collect();
    for limit_nodes in 0..=80usize {
        let mut budget = PamBudget::with_limit((limit_nodes * 128) as u64);
        let Ok(seq) =
            Seq::<i64, SumI64>::from_vec_budgeted(base_data.clone(), &mut Some(&mut budget))
        else {
            assert_eq!(budget.stats().live_nodes, 0);
            continue;
        };
        let snap = seq.share().unwrap();
        if let Ok(sl) = seq.range_slice_budgeted(5, 27, &mut Some(&mut budget)) {
            sl.drop_budgeted(&mut budget);
        }
        if let Ok(chunks) = seq.chunk_by_budgeted(|v| v / 4, &mut Some(&mut budget)) {
            for c in chunks {
                c.drop_budgeted(&mut budget);
            }
        }
        // Partially shared reverse (concat unique + shared!)
        if let Ok(extra) =
            Seq::<i64, SumI64>::from_vec_budgeted(vec![100, 101, 102], &mut Some(&mut budget))
            && let Ok(mixed) =
                Seq::concat_budgeted(extra, seq.share().unwrap(), &mut Some(&mut budget))
            && let Ok(rev) = mixed.reverse_budgeted(&mut Some(&mut budget))
        {
            rev.drop_budgeted(&mut budget);
        }
        if let Ok(sorted) = seq.sort_with_known_order_budgeted(
            OrderTag::Descending,
            Ord::cmp,
            &mut Some(&mut budget),
        ) {
            sorted.drop_budgeted(&mut budget);
        }
        snap.drop_budgeted(&mut budget);
        assert_eq!(
            budget.stats().live_nodes,
            0,
            "leaked nodes at limit_nodes={limit_nodes}"
        );
    }

    // 2. Deep 12,000-element iterative stress test (zero stack overflow)
    let n = 12_000i64;
    let big: Seq<i64, SumI64> = Seq::from_vec((0..n).map(|i| (i * 7919) % 1021).collect()).unwrap();
    let sorted = big.sort_asc().unwrap();
    assert_eq!(sorted.len(), n as u64);
    assert_eq!(sorted.check_invariants_with_order(&StdOrd), Ok(()));
    let sliced = sorted.range_slice(2_000, 10_000).unwrap();
    assert_eq!(sliced.len(), 8_000);
    assert_eq!(sliced.check_invariants_with_order(&StdOrd), Ok(()));
    let chunks = sliced.into_chunk_by(|v| *v).unwrap();
    let total_chunk_elems: u64 = chunks.iter().map(|c| c.len()).sum();
    assert_eq!(total_chunk_elems, 8_000);
}
