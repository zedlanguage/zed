//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) 1x-vs-8x scaling
//! benchmarks for core `zed-rt` persistent operations:
//! - PAM `O(log n)` `remove`, `split`, and `range` by tree size (`2_048 -> 16_384`, `<= 2.0x`),
//! - Large-string `alloc_rope_str` (`8 KiB -> 64 KiB`) `O(log N)` `rope_char_at`,
//!   `rope_split_byte`, and `rope_slice_bytes` (`<= 2.0x`),
//! - `bytes_concat` and `rope_concat` linear `O(n)` (`<= 9.0x`),
//! - `record_with_or_reuse` unique Perceus in-place reuse (`<= 9.0x` work, `ExpectZero` bytes),
//! - `PamTree::filter_budgeted` unchanged-subtree structural sharing (zero node allocations),
//! - `cmp_words` memoized `O(V + E)` structural comparison on independently allocated equal DAGs.

use std::cmp::Ordering;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{PamBudget, PamTree, RtHeap, SumI64, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

pub(crate) type SumTree = PamTree<i64, i64, SumI64>;

fn assert_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_work_ratio: f64,
    max_bytes_ratio: f64,
) {
    eprintln!(
        "[scaling_slice05] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        !report.above_preferred,
        "report `{}` exceeded PREFERRED_RATIO ({PREFERRED_RATIO:.2}x): {report:?}",
        report.name
    );
    assert!(
        report.assert_bytes(expected_bytes).is_ok(),
        "bytes expectation {:?} failed in `{}`: {report:?}",
        expected_bytes,
        report.name
    );
    assert!(
        report.work_ratio <= max_work_ratio,
        "work ratio exceeded {max_work_ratio:.2}x in `{}`: {:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "bytes ratio exceeded {max_bytes_ratio:.2}x in `{}`: {:.2}x",
            report.name,
            br
        );
    }
}

#[path = "scaling_slice05/fixtures.rs"]
mod fixtures;
use fixtures::{BytesPairFixture, RecordFixture, RopeFixture, SharedChainFixture, build_sum_tree};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn slice05_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. O(log n) shared remove by size (2_048 -> 16_384, <= 2.0x work & bytes)
    let r_remove = check_scaling_allocating(
        "pam_remove_by_size",
        2_048,
        3,
        |n| (build_sum_tree(n).expect("build_sum_tree"), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            for i in 0..2_000i64 {
                let k = (i.wrapping_mul(73)) % *len;
                let shared = base.share().expect("share");
                let (after, removed) = shared.remove(&k).expect("remove");
                acc = acc
                    .wrapping_add(after.summary())
                    .wrapping_add(i128::from(removed.expect("key present")));
            }
            acc
        },
    )?;
    assert_scaling(&r_remove, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 2. O(log n) shared split by size (2_048 -> 16_384, <= 2.0x work & bytes)
    let r_split = check_scaling_allocating(
        "pam_split_by_size",
        2_048,
        3,
        |n| (build_sum_tree(n).expect("build_sum_tree"), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            for i in 0..2_000i64 {
                let k = (i.wrapping_mul(89)) % *len;
                let shared = base.share().expect("share");
                let (l, found, r) = shared.split(&k).expect("split");
                assert!(found.is_some());
                acc = acc.wrapping_add(l.summary()).wrapping_add(r.summary());
            }
            acc
        },
    )?;
    assert_scaling(&r_split, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 3. O(log n) range sub-tree slice by size (2_048 -> 16_384, O(n)-wide spans, <= 2.0x)
    let r_range = check_scaling_allocating(
        "pam_range_by_size",
        2_048,
        3,
        |n| (build_sum_tree(n).expect("build_sum_tree"), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            let q = (*len / 4).max(1);
            for i in 0..2_000i64 {
                let off = i % q;
                let lo = off;
                let hi = (*len - 1) - off;
                let sub = base.range(&lo, &hi).expect("range");
                acc = acc.wrapping_add(sub.summary());
            }
            acc
        },
    )?;
    assert_scaling(&r_range, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 4. PamTree::filter_budgeted keeping all entries allocates ZERO fresh PAM nodes.
    let r_filter_same = check_scaling(
        "pam_filter_unchanged_zero_alloc",
        2_048,
        3,
        |n| {
            let mut b = PamBudget::new();
            let t: SumTree = PamTree::from_sorted_budgeted(
                (0..n).map(|i| (i as i64, i as i64 + 1)),
                &mut Some(&mut b),
            )
            .expect("from_sorted_budgeted");
            (b, t)
        },
        |(budget, tree)| {
            let mut local_b = PamBudget::new();
            let before = local_b.stats().total_allocs;
            let kept = tree
                .filter_budgeted(|_, _| true, &mut Some(&mut local_b))
                .expect("filter_budgeted");
            assert_eq!(local_b.stats().total_allocs, before);
            let s = kept.summary();
            let _ = budget.stats().live_nodes;
            (kept, s)
        },
    )?;
    assert_scaling(
        &r_filter_same,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    );

    // SAFETY: Test operates on live Words allocated in each fixture's local RtHeap.
    unsafe {
        // 5. Single alloc_rope_str (8 KiB -> 64 KiB) has O(log N) char_at with 0 leaks.
        let r_char_at = check_scaling(
            "rope_char_at_large_alloc_by_size",
            8_192,
            3,
            |n| RopeFixture::new(n, 0).expect("RopeFixture::new"),
            |fx| {
                let mut acc = 0u64;
                for i in 0..8_000u64 {
                    let idx = (i.wrapping_mul(131)) % fx.chars;
                    let ch = fx.heap.rope_char_at(fx.rope, idx).expect("rope_char_at");
                    acc = acc.wrapping_add(u64::from(ch));
                }
                acc
            },
        )?;
        assert_scaling(&r_char_at, BytesExpectation::ExpectZero, 2.0, 2.0);

        // 6. rope_split_byte measured WITHOUT setup/teardown noise,
        // verifying exact split lengths and boundary bytes at every split.
        let r_split_rope = check_scaling_fresh(
            "rope_split_large_alloc_by_size",
            8_192,
            3,
            |n| RopeFixture::new(n, 4_000).expect("RopeFixture::new"),
            |mut fx| {
                let blen = fx.boundaries.len().max(1);
                let mut acc = 0u64;
                for i in 0..2_000usize {
                    let pos = fx.boundaries[(i.wrapping_mul(97)) % blen];
                    let (l, r) = fx
                        .heap
                        .rope_split_byte(fx.rope, pos)
                        .expect("rope_split_byte");
                    let ll = fx.heap.rope_byte_len(l).expect("rope_byte_len l");
                    let rl = fx.heap.rope_byte_len(r).expect("rope_byte_len r");
                    assert_eq!(ll, pos);
                    assert_eq!(rl, fx.total_bytes - pos);
                    let edge_l = fx.heap.rope_byte_at(l, ll - 1).expect("rope_byte_at l");
                    let edge_r = fx.heap.rope_byte_at(r, 0).expect("rope_byte_at r");
                    assert_eq!(edge_l, fx.text_bytes[(pos - 1) as usize]);
                    assert_eq!(edge_r, fx.text_bytes[pos as usize]);
                    acc = acc
                        .wrapping_add(ll)
                        .wrapping_add(u64::from(edge_l))
                        .wrapping_add(u64::from(edge_r));
                    fx.produced.push(l);
                    fx.produced.push(r);
                }
                (fx, acc)
            },
        )?;
        assert_scaling(&r_split_rope, BytesExpectation::MustAllocate, 2.0, 2.0);

        // 7. rope_slice_bytes measured WITHOUT setup/teardown noise (O(log N) <= 2.0x).
        let r_slice_rope = check_scaling_fresh(
            "rope_slice_large_alloc_by_size",
            8_192,
            3,
            |n| RopeFixture::new(n, 2_000).expect("RopeFixture::new"),
            |mut fx| {
                let blen = fx.boundaries.len();
                let quarter = (blen / 4).max(1);
                let mut acc = 0u64;
                for i in 0..2_000usize {
                    let lo_idx = (i.wrapping_mul(53)) % quarter;
                    let hi_idx = (blen - 1) - ((i.wrapping_mul(71)) % quarter);
                    let start = fx.boundaries[lo_idx];
                    let end = fx.boundaries[hi_idx];
                    let sl = fx
                        .heap
                        .rope_slice_bytes(fx.rope, start, end)
                        .expect("rope_slice_bytes");
                    let slen = fx.heap.rope_byte_len(sl).expect("slice byte_len");
                    assert_eq!(slen, end - start);
                    let first = fx.heap.rope_byte_at(sl, 0).expect("slice first");
                    let last = fx.heap.rope_byte_at(sl, slen - 1).expect("slice last");
                    assert_eq!(first, fx.text_bytes[start as usize]);
                    assert_eq!(last, fx.text_bytes[(end - 1) as usize]);
                    acc = acc
                        .wrapping_add(slen)
                        .wrapping_add(u64::from(first))
                        .wrapping_add(u64::from(last));
                    fx.produced.push(sl);
                }
                (fx, acc)
            },
        )?;
        assert_scaling(&r_slice_rope, BytesExpectation::MustAllocate, 2.0, 2.0);

        // 8. bytes_concat measured WITHOUT setup/teardown noise, asserting boundary bytes.
        let r_bytes = check_scaling_fresh(
            "bytes_concat_linear",
            4_096,
            3,
            |n| BytesPairFixture::new(n).expect("BytesPairFixture::new"),
            |mut fx| {
                let mut acc = 0usize;
                for _ in 0..32 {
                    let cat = fx.heap.bytes_concat(fx.wa, fx.wb).expect("bytes_concat");
                    let clen = fx.heap.bytes_len(cat).expect("bytes_len");
                    assert_eq!(clen, fx.len * 2);
                    assert_eq!(fx.heap.bytes_get(cat, 0), Ok(0x5A));
                    assert_eq!(fx.heap.bytes_get(cat, fx.len), Ok(0xA5));
                    acc = acc.wrapping_add(clen);
                    fx.produced.push(cat);
                }
                (fx, acc)
            },
        )?;
        assert_scaling(
            &r_bytes,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            PREFERRED_RATIO,
        );

        // 9. Repeated 1,024-byte rope leaf appends are O(1) amortized (O(n) total, <= 9.0x).
        let r_rope_1k = check_scaling_allocating(
            "rope_append_1024b_linear",
            512,
            3,
            |n| (n, "Q".repeat(1_024)),
            |&(n, ref chunk_text)| {
                let mut heap = RtHeap::new();
                let chunk = heap.alloc_rope_str(chunk_text).expect("alloc chunk");
                let mut rope = heap.alloc_rope_str("").expect("alloc empty rope");
                for _ in 0..n {
                    let next = heap.rope_concat(rope, chunk).expect("rope_concat");
                    heap.dec_rc(rope).expect("dec_rc prev rope");
                    rope = next;
                }
                let total = heap.rope_byte_len(rope).expect("rope_byte_len");
                assert_eq!(total, (n as u64) * 1_024);
                heap.dec_rc(rope).expect("dec_rc final rope");
                heap.dec_rc(chunk).expect("dec_rc chunk");
                assert_eq!(heap.live_objects(), 0);
                total
            },
        )?;
        assert_scaling(
            &r_rope_1k,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            PREFERRED_RATIO,
        );

        // 10. record_with_or_reuse unique in-place updates (2_000 -> 16_000 ops, 0 allocs,
        // fixture returned so teardown runs outside measurement).
        let r_rec = check_scaling_fresh(
            "record_unique_with_reuse",
            2_000,
            3,
            |ops| RecordFixture::new(ops).expect("RecordFixture::new"),
            |mut fx| {
                let allocs_before = fx.heap.stats().total_allocs;
                let reuses_before = fx.heap.stats().total_reuses;
                for i in 0..fx.ops {
                    let fid = ((i as u32) % 16) * 3;
                    fx.rec = fx
                        .heap
                        .record_with_or_reuse(fx.rec, fid, Word::int(i as i64))
                        .expect("record_with_or_reuse");
                }
                assert_eq!(fx.heap.stats().total_allocs, allocs_before);
                assert_eq!(fx.heap.stats().total_reuses - reuses_before, fx.ops as u64);
                let out = fx.heap.record_get(fx.rec, 0).expect("record_get").payload();
                (fx, out)
            },
        )?;
        assert_scaling(&r_rec, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);

        // 11. O(V + E) cmp_words on two INDEPENDENTLY ALLOCATED equal binary DAGs
        // (`A_{i+1} = (A_i, A_i)` vs `B_{i+1} = (B_i, B_i)`, 2^n tree paths, a != b everywhere)
        // plus independently allocated repeated arrays `[X_a; n]` vs `[X_b; n]` (`X_a != X_b`).
        // Exercises `equal_memo` and `MarkEqual` genuinely; fixture returned to drop post-PMU.
        let r_cmp_dag = check_scaling_fresh(
            "cmp_words_independent_equal_dags_linear",
            256,
            3,
            |n| SharedChainFixture::new(n).expect("SharedChainFixture::new"),
            |fix| {
                let c1 = fix
                    .heap
                    .cmp_words(fix.dag_a, fix.dag_b)
                    .expect("cmp_words dag");
                let c2 = fix
                    .heap
                    .cmp_words(fix.rep_a, fix.rep_b)
                    .expect("cmp_words rep");
                assert_eq!(c1, Ordering::Equal);
                assert_eq!(c2, Ordering::Equal);
                (fix, u64::from(c1 == c2))
            },
        )?;
        r_cmp_dag.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert_scaling(
            &r_cmp_dag,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            PREFERRED_RATIO,
        );
    }
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
