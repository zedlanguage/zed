//! `O(n log n)` 1x-vs-8x scaling tests for `zed-intern` measuring both retired
//! CPU instructions and allocated heap bytes via `zed-benchkit`.
//!
//! Because [`CountingAllocator`] tracks process-wide heap bytes, all scaling
//! benchmarks execute sequentially from one test entry point so concurrent test
//! threads cannot contaminate allocation counts.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::{SpellingIndex, StringInterner, SymId, SymMap, SymSet};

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
    if expect_heap_allocs {
        assert!(
            report.bytes_ratio.is_some(),
            "{} expected CountingAllocator to observe heap allocations",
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
        assert_eq!(
            report.bytes_large, 0,
            "{} unexpectedly allocated {} bytes on heap",
            report.name, report.bytes_large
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
            black_box(interner);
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
            black_box(index);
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
            let mut hits = Vec::with_capacity(queries.len());
            for q in queries {
                if let Some(best) = index.nearest(interner, q) {
                    hits.push(best.sym);
                }
            }
            assert_eq!(hits.len(), queries.len());
            black_box(hits);
        },
    )?;
    assert_linear_scaling(&report, true);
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
            black_box((index, found));
        },
    )?;
    assert_linear_scaling(&report, true);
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
            black_box((set, map, acc));
        },
    )?;
    assert_linear_scaling(&report, true);
    Ok(())
}

fn bench_spelling_adversarial_folded_bucket() -> Result<(), BenchError> {
    // S1-16: `n` distinct case variants of a 16-letter identifier all collide in
    // one folded bucket; `n` `nearest` queries against underscore-separated
    // variants must stay `O(n log n)` (`<= 9.0x`), never `Theta(n^2)`.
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
    assert_linear_scaling(&report, true);
    Ok(())
}

#[test]
fn zed_intern_scaling_suite() -> Result<(), BenchError> {
    bench_bulk_interning()?;
    bench_bulk_lookup_and_resolve()?;
    bench_spelling_build_by_n()?;
    bench_spelling_query_by_n()?;
    bench_spelling_build_and_query_by_word_len()?;
    bench_spelling_adversarial_folded_bucket()?;
    bench_dense_sym_map_and_set()?;
    Ok(())
}
