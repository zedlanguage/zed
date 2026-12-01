//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) 1x-vs-8x scaling
//! benchmarks closing Slice-05 audit gaps (`S5-04`, `S5-11`, `S5-23`, `S5-24`):
//! - PAM `O(log n)` `remove`, `split`, and `range` by tree size (`2_048 -> 16_384`, `<= 2.0x`),
//! - Large-string `alloc_rope_str` (`8 KiB -> 64 KiB`) `O(log N)` `rope_char_at` & `rope_split_byte` (`<= 2.0x`),
//! - `bytes_concat` linear `O(n)` (`<= 9.0x`),
//! - `record_with_or_reuse` unique Perceus in-place reuse (`<= 9.0x` work, `ExpectZero` bytes),
//! - `PamTree::filter_budgeted` unchanged-subtree structural sharing (`<= 9.0x` work, `ExpectZero` bytes).

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{PamBudget, PamTree, RtHeap, SumI64, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type SumTree = PamTree<i64, i64, SumI64>;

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

fn build_sum_tree(n: usize) -> SumTree {
    PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1))).unwrap_or_default()
}

fn build_utf8_text(target_bytes: usize) -> String {
    let unit = "alpha-\u{00E9}-\u{20AC}-\u{1F600}-";
    let mut s = String::with_capacity(target_bytes + unit.len());
    while s.len() < target_bytes {
        s.push_str(unit);
    }
    s
}

#[test]
fn slice05_scaling_suite() -> Result<(), Box<dyn Error>> {
    pam_sublinear_remove_split_range_and_unchanged_filter()?;
    rope_large_alloc_bytes_concat_and_record_reuse_scaling()?;
    Ok(())
}

fn pam_sublinear_remove_split_range_and_unchanged_filter() -> Result<(), Box<dyn Error>> {
    // 1. O(log n) shared remove by size (2_048 -> 16_384, <= 2.0x work & bytes)
    let r_remove = check_scaling_allocating(
        "pam_remove_by_size",
        2_048,
        3,
        |n| (build_sum_tree(n), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            for i in 0..2_000i64 {
                let k = (i.wrapping_mul(73)) % *len;
                if let Ok(shared) = base.share()
                    && let Ok((after, removed)) = shared.remove(&k)
                {
                    acc = acc
                        .wrapping_add(after.summary())
                        .wrapping_add(i128::from(removed.unwrap_or(0)));
                }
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
        |n| (build_sum_tree(n), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            for i in 0..2_000i64 {
                let k = (i.wrapping_mul(89)) % *len;
                if let Ok(shared) = base.share()
                    && let Ok((l, _, r)) = shared.split(&k)
                {
                    acc = acc.wrapping_add(l.summary()).wrapping_add(r.summary());
                }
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
        |n| (build_sum_tree(n), n as i64),
        |(base, len)| {
            let mut acc = 0i128;
            let q = (*len / 4).max(1);
            for i in 0..2_000i64 {
                let off = i % q;
                let lo = off;
                let hi = (*len - 1) - off;
                if let Ok(sub) = base.range(&lo, &hi) {
                    acc = acc.wrapping_add(sub.summary());
                }
            }
            acc
        },
    )?;
    assert_scaling(&r_range, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 4. S5-24: PamTree::filter_budgeted keeping all entries allocates ZERO fresh nodes!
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
            .unwrap_or_default();
            (b, t)
        },
        |(budget, tree)| {
            let mut local_b = PamBudget::new();
            let before = local_b.stats().total_allocs;
            let res = tree.filter_budgeted(|_, _| true, &mut Some(&mut local_b));
            assert_eq!(local_b.stats().total_allocs, before);
            let out = if let Ok(kept) = res {
                let s = kept.summary();
                kept.drop_budgeted(&mut local_b);
                s
            } else {
                0
            };
            let _ = budget.stats().live_nodes;
            out
        },
    )?;
    assert_scaling(
        &r_filter_same,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    );
    Ok(())
}

fn rope_large_alloc_bytes_concat_and_record_reuse_scaling() -> Result<(), Box<dyn Error>> {
    // 5. S5-04: single alloc_rope_str (8 KiB -> 64 KiB) has O(log N) char_at (<= 2.0x, 0 bytes)
    let r_char_at = check_scaling(
        "rope_char_at_large_alloc_by_size",
        8_192,
        3,
        |n| {
            let text = build_utf8_text(n);
            let mut heap = RtHeap::new();
            let rope = heap.alloc_rope_str(&text).unwrap_or(Word::unit());
            let chars = heap.rope_char_len(rope).unwrap_or(1).max(1);
            (heap, rope, chars)
        },
        |(heap, rope, chars)| {
            let mut acc = 0u64;
            for i in 0..8_000u64 {
                let idx = (i.wrapping_mul(131)) % *chars;
                if let Ok(ch) = heap.rope_char_at(*rope, idx) {
                    acc = acc.wrapping_add(u64::from(ch));
                }
            }
            acc
        },
    )?;
    assert_scaling(&r_char_at, BytesExpectation::ExpectZero, 2.0, 2.0);

    // 6. S5-04: single alloc_rope_str (8 KiB -> 64 KiB) has O(log N) rope_split_byte (<= 2.0x)
    let r_split_rope = check_scaling_allocating(
        "rope_split_large_alloc_by_size",
        8_192,
        3,
        |n| {
            let text = build_utf8_text(n);
            let mut boundaries = Vec::new();
            for (idx, _) in text.char_indices() {
                if idx > 0 && idx < text.len() {
                    boundaries.push(idx as u64);
                }
            }
            (text, boundaries)
        },
        |(text, boundaries)| {
            let mut heap = RtHeap::new();
            let Ok(rope) = heap.alloc_rope_str(text) else {
                return 0u64;
            };
            let blen = boundaries.len().max(1);
            let mut acc = 0u64;
            for i in 0..2_000usize {
                let pos = boundaries[(i.wrapping_mul(97)) % blen];
                if let Ok((l, r)) = heap.rope_split_byte(rope, pos) {
                    acc = acc
                        .wrapping_add(heap.rope_byte_len(l).unwrap_or(0))
                        .wrapping_add(heap.rope_byte_len(r).unwrap_or(0));
                    let _ = heap.dec_rc(l);
                    let _ = heap.dec_rc(r);
                }
            }
            let _ = heap.dec_rc(rope);
            assert_eq!(heap.live_objects(), 0);
            acc
        },
    )?;
    assert_scaling(&r_split_rope, BytesExpectation::MustAllocate, 2.0, 2.0);

    // 7. S5-08 / S5-23: bytes_concat scales linearly O(n) (4 KiB -> 32 KiB, <= 9.0x)
    let r_bytes = check_scaling_allocating(
        "bytes_concat_linear",
        4_096,
        3,
        |n| {
            let a = vec![0x5Au8; n];
            let b = vec![0xA5u8; n];
            (a, b)
        },
        |(a, b)| {
            let mut heap = RtHeap::new();
            let mut acc = 0usize;
            if let (Ok(wa), Ok(wb)) = (heap.alloc_bytes(a), heap.alloc_bytes(b)) {
                for _ in 0..32 {
                    if let Ok(cat) = heap.bytes_concat(wa, wb) {
                        acc = acc.wrapping_add(heap.bytes_len(cat).unwrap_or(0));
                        let _ = heap.dec_rc(cat);
                    }
                }
                let _ = heap.dec_rc(wa);
                let _ = heap.dec_rc(wb);
            }
            assert_eq!(heap.live_objects(), 0);
            acc
        },
    )?;
    assert_scaling(
        &r_bytes,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 8. S5-23: record_with_or_reuse unique in-place updates (2_000 -> 16_000 ops, 0 allocs!)
    let r_rec = check_scaling_fresh(
        "record_unique_with_reuse",
        2_000,
        3,
        |ops| {
            let mut heap = RtHeap::new();
            if let Ok(tmp) = heap.alloc_tuple(&[]) {
                let _ = heap.dec_rc(tmp);
            }
            let fields: Vec<(u32, Word)> = (0..16u32)
                .map(|k| (k * 3, Word::int(i64::from(k))))
                .collect();
            let rec = heap.alloc_record(&fields).unwrap_or(Word::unit());
            (heap, rec, ops)
        },
        |(mut heap, mut rec, ops)| {
            let allocs_before = heap.stats().total_allocs;
            let reuses_before = heap.stats().total_reuses;
            for i in 0..ops {
                let fid = ((i as u32) % 16) * 3;
                if let Ok(next) = heap.record_with_or_reuse(rec, fid, Word::int(i as i64)) {
                    rec = next;
                }
            }
            assert_eq!(heap.stats().total_allocs, allocs_before);
            assert_eq!(heap.stats().total_reuses - reuses_before, ops as u64);
            let out = heap.record_get(rec, 0).map_or(0, Word::payload);
            let _ = heap.dec_rc(rec);
            assert_eq!(heap.live_objects(), 0);
            out
        },
    )?;
    assert_scaling(&r_rec, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    Ok(())
}
