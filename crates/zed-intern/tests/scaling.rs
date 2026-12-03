//! `O(n log n)` 1x-vs-8x scaling tests for `zed-intern` measuring both retired
//! CPU instructions and allocated heap bytes via `zed-benchkit`.
//!
//! Because [`CountingAllocator`] tracks process-wide heap bytes, all scaling
//! benchmarks execute sequentially from one test entry point so concurrent test
//! threads cannot contaminate allocation counts.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::{SpellingIndex, SpellingScope, StringInterner, SymId, SymMap, SymSet};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct SplitMix(u64);

impl SplitMix {
    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) >> 32) as u32
    }
}

fn gen_unique_names(n: usize, seed: u64) -> Vec<String> {
    let mut rng = SplitMix(seed);
    (0..n)
        .map(|_| format!("sym_{:08x}", rng.next_u32()))
        .collect()
}

fn assert_linear_scaling(report: &ScalingReport, expect_heap_allocs: bool) {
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
        report.work_ratio < HARD_LIMIT_RATIO,
        "{} work scaling exceeded limit: {:.2}x ({:?}: {} -> {})",
        report.name,
        report.work_ratio,
        report.metric,
        report.work_small,
        report.work_large
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work scaling exceeded preferred 9.0x target: {:.2}x",
        report.name,
        report.work_ratio
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work did not scale linearly (possible DCE): {report:?}",
        report.name
    );
    if expect_heap_allocs {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
            "{} expected CountingAllocator to observe positive heap allocations: {report:?}",
            report.name
        );
        if let Some(br) = report.bytes_ratio {
            assert!(
                br < HARD_LIMIT_RATIO,
                "{} byte scaling exceeded limit: {:.2}x ({} -> {})",
                report.name,
                br,
                report.bytes_small,
                report.bytes_large
            );
            assert!(
                br <= PREFERRED_RATIO,
                "{} byte scaling exceeded preferred 9.0x target: {:.2}x",
                report.name,
                br
            );
        }
    } else {
        assert!(
            report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
            "{} unexpectedly allocated bytes on heap: {report:?}",
            report.name
        );
    }
}

fn bench_bulk_interning() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_bulk_intern",
        1_024,
        3,
        |n| gen_unique_names(n, 0x1111_2222),
        |names| {
            let mut interner = StringInterner::new();
            for name in names {
                let _ = interner.intern(name);
            }
            assert_eq!(interner.len(), names.len());
            black_box(interner)
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_bulk_lookup_and_resolve() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_bulk_lookup_resolve",
        1_024,
        3,
        |n| {
            let names = gen_unique_names(n, 0x3333_4444);
            let mut interner = StringInterner::with_capacity(n, n * 12);
            let ids: Vec<SymId> = names.iter().map(|s| interner.intern(s)).collect();
            (interner, names, ids)
        },
        |(interner, names, ids)| {
            let mut total_bytes = 0usize;
            for (name, &expected) in names.iter().zip(ids.iter()) {
                let found = interner.get(name);
                assert_eq!(found, Some(expected));
                if let Some(resolved) = interner.resolve(expected) {
                    total_bytes += resolved.len();
                }
            }
            black_box(total_bytes);
        },
    )?;
    assert_linear_scaling(&report, false);
    Ok(())
}

fn bench_spelling_build_by_n() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_spelling_build_n",
        512,
        3,
        |n| {
            let names = gen_unique_names(n, 0x5555_6666);
            let mut interner = StringInterner::with_capacity(n, n * 12);
            for name in &names {
                let _ = interner.intern(name);
            }
            interner
        },
        |interner| {
            let index = SpellingIndex::from_interner(interner);
            assert_eq!(index.len(), interner.len());
            black_box(index)
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_spelling_query_by_n() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_spelling_query_n",
        512,
        3,
        |n| {
            let names = gen_unique_names(n, 0x7777_8888);
            let mut interner = StringInterner::with_capacity(n, n * 12);
            for name in &names {
                let _ = interner.intern(name);
            }
            let index = SpellingIndex::from_interner(&interner);
            let queries: Vec<String> = names
                .iter()
                .map(|s| format!("z{}", s.get(1..).unwrap_or("")))
                .collect();
            (interner, index, queries)
        },
        |(interner, index, queries)| {
            let mut hits = 0usize;
            for q in queries {
                if let Some(best) = index.nearest(interner, q) {
                    hits += 1;
                    black_box(best.sym);
                }
            }
            assert_eq!(hits, queries.len());
            black_box(hits);
        },
    )?;
    // C1-14: `nearest` uses zero-allocation `TopMatches::One` and inline `SeenSyms`.
    assert_linear_scaling(&report, false);
    Ok(())
}

fn bench_spelling_build_and_query_by_word_len() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_intern_spelling_word_len_l",
        128,
        3,
        |word_len| {
            let mut rng = SplitMix(0x9999_aaaa);
            let mut interner = StringInterner::new();
            let mut queries = Vec::with_capacity(32);
            for _ in 0..32 {
                let mut text = String::with_capacity(word_len);
                let mut typo = String::with_capacity(word_len);
                let mid = word_len / 2;
                for i in 0..word_len {
                    let ch = (b'a' + (rng.next_u32() % 26) as u8) as char;
                    text.push(ch);
                    if i == mid {
                        typo.push(if ch == 'a' { 'b' } else { 'a' });
                    } else {
                        typo.push(ch);
                    }
                }
                let _ = interner.intern(&text);
                queries.push(typo);
            }
            (interner, queries)
        },
        |(interner, queries)| {
            let index = SpellingIndex::from_interner(interner);
            let mut found = 0usize;
            for q in queries {
                if index.nearest(interner, q).is_some() {
                    found += 1;
                }
            }
            assert_eq!(found, queries.len());
            black_box((index, found))
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_spelling_repeated_letter_lookup() -> Result<(), BenchError> {
    // A1-04: indexing `a^(L-1)` and querying `a^L` must verify the candidate
    // once (`O(L)`), never `Theta(L^2)`.
    let report = check_scaling(
        "zed_intern_spelling_repeated_letter_l",
        128,
        3,
        |word_len| {
            let mut interner = StringInterner::new();
            let target = "a".repeat(word_len - 1);
            let query = "a".repeat(word_len);
            let sym = interner.intern(&target);
            let mut index = SpellingIndex::new();
            assert!(index.insert(&interner, sym));
            (interner, index, query, sym)
        },
        |(interner, index, query, sym)| {
            let mut acc = 0usize;
            for _ in 0..64 {
                let hit = index.nearest(interner, query);
                assert_eq!(hit.map(|s| s.sym), Some(*sym));
                acc = acc.wrapping_add(1);
            }
            black_box(acc);
        },
    )?;
    // `word_len > 64` allocates linear `PrefixHash` heap vectors (`O(L)`).
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_spelling_adversarial_edit_bucket() -> Result<(), BenchError> {
    // C1-07: `n` shared-stem Unicode symbols collide in one `DelAt` bucket;
    // `n` `nearest` queries must stay `O(n log n)` (`<= 9.0x`) with zero heap
    // allocation instead of `Theta(n^2 log n)`.
    let report = check_scaling(
        "zed_intern_spelling_edit_bucket_queries",
        512,
        3,
        |n| {
            let mut interner = StringInterner::with_capacity(n, n * 8);
            let mut index = SpellingIndex::with_capacity(n, n * 8);
            for i in 0..n as u32 {
                let ch = char::from_u32(0x0100 + i).unwrap_or('a');
                let s = format!("item_{ch}");
                let id = interner.intern(&s);
                let _ = index.insert(&interner, id);
            }
            let queries: Vec<String> = (0..n as u32)
                .map(|i| {
                    let ch = char::from_u32(0x2000 + i).unwrap_or('z');
                    format!("item_{ch}")
                })
                .collect();
            (interner, index, queries)
        },
        |(interner, index, queries)| {
            let mut acc = 0usize;
            for q in queries {
                let best = index.nearest(interner, q);
                assert!(best.is_some());
                if let Some(hit) = best {
                    acc = acc.wrapping_add(hit.sym.index() + 1);
                }
            }
            black_box(acc);
        },
    )?;
    assert_linear_scaling(&report, false);
    Ok(())
}

fn bench_spelling_adversarial_folded_bucket() -> Result<(), BenchError> {
    // `n` distinct case variants of a 16-letter identifier all collide in one
    // folded bucket; `n` `nearest` queries against underscore-separated variants
    // must stay `O(n log n)` (`<= 9.0x`) with zero heap allocations.
    let report = check_scaling(
        "zed_intern_spelling_folded_bucket_queries",
        512,
        3,
        |n| {
            let mut interner = StringInterner::with_capacity(n, n * 16);
            let mut index = SpellingIndex::with_capacity(n, n * 16);
            for mask in 0..n as u32 {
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
                let id = interner.intern(&s);
                let _ = index.insert(&interner, id);
            }
            let queries: Vec<String> = (0..n)
                .map(|i| {
                    let mut q = String::with_capacity(18);
                    let mask = (i as u32).wrapping_mul(31);
                    for bit in 0..16 {
                        if bit == 4 || bit == 11 {
                            q.push('_');
                        }
                        let base = b'a' + (bit as u8);
                        let ch = if ((mask >> bit) & 1) != 0 {
                            base.to_ascii_uppercase()
                        } else {
                            base
                        };
                        q.push(ch as char);
                    }
                    q
                })
                .collect();
            (interner, index, queries)
        },
        |(interner, index, queries)| {
            let mut hits = 0usize;
            for q in queries {
                if let Some(best) = index.nearest(interner, q) {
                    hits = hits.wrapping_add(best.sym.index() + 1);
                }
            }
            assert!(hits > 0);
            black_box(hits);
        },
    )?;
    assert_linear_scaling(&report, false);
    Ok(())
}

fn bench_spelling_disjoint_scope_sweep() -> Result<(), BenchError> {
    // A1-14: `k` invisible case variants in an exited scope + `k` unrelated
    // visible names in an active scope; `k` folded queries must stay `O(k)`
    // (`<= 9.0x`), never `Theta(k^2)`.
    let report = check_scaling(
        "zed_intern_spelling_disjoint_scope_sweep",
        512,
        3,
        |k| {
            let mut interner = StringInterner::with_capacity(2 * k, k * 32);
            let mut variants = Vec::with_capacity(k);
            let mut unrelated = Vec::with_capacity(k);
            for i in 0..k as u32 {
                let mut v = String::with_capacity(16);
                for bit in 0..16 {
                    let base = b'a' + (bit as u8);
                    let ch = if ((i >> bit) & 1) != 0 {
                        base.to_ascii_uppercase()
                    } else {
                        base
                    };
                    v.push(ch as char);
                }
                variants.push(interner.intern(&v));
                unrelated.push(interner.intern(&format!("visible_item_{i:06}")));
            }
            let mut scope = SpellingScope::with_capacity(2 * k, k * 32);
            scope.enter_scope();
            for &sym in &variants {
                let _ = scope.bind(&interner, sym);
            }
            assert!(scope.exit_scope(&interner));
            scope.enter_scope();
            for &sym in &unrelated {
                let _ = scope.bind(&interner, sym);
            }
            let queries: Vec<String> = (0..k)
                .map(|i| {
                    if i % 2 == 0 {
                        "abcd_efgh_ijkl_mnop".to_owned()
                    } else {
                        "ab_cd_efgh_ijkl_mnop".to_owned()
                    }
                })
                .collect();
            (interner, scope, queries)
        },
        |(interner, scope, queries)| {
            let mut misses = 0usize;
            for q in queries {
                if scope.nearest(interner, q).is_none() {
                    misses += 1;
                }
            }
            assert_eq!(misses, queries.len());
            black_box(misses);
        },
    )?;
    assert_linear_scaling(&report, false);
    Ok(())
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
    assert_linear_scaling(&report, true);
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

fn bench_quadratic_negative_control() {
    let quad_ctrl = check_scaling(
        "zed_intern_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_ctrl, Err(BenchError::WorkLimitExceeded { .. })),
        "zed-intern quadratic negative control must fail with WorkLimitExceeded, got {quad_ctrl:?}"
    );
}

#[test]
fn zed_intern_scaling_suite() -> Result<(), BenchError> {
    bench_bulk_interning()?;
    bench_bulk_lookup_and_resolve()?;
    bench_spelling_build_by_n()?;
    bench_spelling_query_by_n()?;
    bench_spelling_build_and_query_by_word_len()?;
    bench_spelling_repeated_letter_lookup()?;
    bench_spelling_adversarial_edit_bucket()?;
    bench_spelling_adversarial_folded_bucket()?;
    bench_spelling_disjoint_scope_sweep()?;
    bench_dense_sym_map_and_set()?;
    bench_sym_map_and_set_eq_sparse_tail_o1()?;
    bench_quadratic_negative_control();
    Ok(())
}
