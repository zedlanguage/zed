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
use zed_rt::{PamBudget, PamError, PamTree, RtError, RtHeap, SumI64, Word};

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

fn build_sum_tree(n: usize) -> Result<SumTree, PamError> {
    PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1)))
}

fn build_utf8_text(target_bytes: usize) -> String {
    let unit = "alpha-\u{00E9}-\u{20AC}-\u{1F600}-";
    let mut s = String::with_capacity(target_bytes + unit.len());
    while s.len() < target_bytes {
        s.push_str(unit);
    }
    s
}

struct RopeFixture {
    heap: RtHeap,
    rope: Word,
    chars: u64,
    total_bytes: u64,
    boundaries: Vec<u64>,
    text_bytes: Vec<u8>,
    produced: Vec<Word>,
}

impl RopeFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture queries raw rope Word on own RtHeap"
    )]
    fn new(target_bytes: usize, reserve_produced: usize) -> Result<Self, RtError> {
        let text = build_utf8_text(target_bytes);
        let mut boundaries = Vec::new();
        for (idx, _) in text.char_indices() {
            if idx > 0 && idx < text.len() {
                boundaries.push(idx as u64);
            }
        }
        let mut heap = RtHeap::new();
        let rope = heap.alloc_rope_str(&text)?;
        // SAFETY: `rope` was just allocated in `heap`.
        let chars = unsafe { heap.rope_char_len(rope)? };
        assert!(chars > 0);
        let total_bytes = text.len() as u64;
        Ok(Self {
            heap,
            rope,
            chars,
            total_bytes,
            boundaries,
            text_bytes: text.into_bytes(),
            produced: Vec::with_capacity(reserve_produced),
        })
    }
}

impl Drop for RopeFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw rope Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: Every produced Word and `self.rope` belong to `self.heap` and are released once.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            if !self.rope.is_unit() {
                assert_eq!(self.heap.dec_rc(self.rope), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

struct BytesPairFixture {
    heap: RtHeap,
    wa: Word,
    wb: Word,
    len: usize,
    produced: Vec<Word>,
}

impl BytesPairFixture {
    fn new(len: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        let wa = heap.alloc_bytes(&vec![0x5Au8; len])?;
        let wb = heap.alloc_bytes(&vec![0xA5u8; len])?;
        Ok(Self {
            heap,
            wa,
            wb,
            len,
            produced: Vec::with_capacity(32),
        })
    }
}

impl Drop for BytesPairFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw Bytes Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: Every Word belongs to `self.heap` and is released once on Drop.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            for w in [self.wa, self.wb] {
                if !w.is_unit() {
                    assert_eq!(self.heap.dec_rc(w), Ok(()));
                }
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

struct RecordFixture {
    heap: RtHeap,
    rec: Word,
    ops: usize,
}

impl RecordFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds unique Record Word on own RtHeap"
    )]
    fn new(ops: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        let fields: Vec<(u32, Word)> = (0..16u32)
            .map(|k| (k * 3, Word::int(i64::from(k))))
            .collect();
        // SAFETY: All Words belong exclusively to `heap` and `tmp` is released immediately.
        let rec = unsafe {
            let tmp = heap.alloc_tuple(&[])?;
            heap.dec_rc(tmp)?;
            heap.alloc_record(&fields)?
        };
        Ok(Self { heap, rec, ops })
    }
}

impl Drop for RecordFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw Record Word on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: `self.rec` belongs to `self.heap` and is released once on Drop.
        unsafe {
            if !self.rec.is_unit() {
                assert_eq!(self.heap.dec_rc(self.rec), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

struct SharedChainFixture {
    heap: RtHeap,
    dag_a: Word,
    dag_b: Word,
    rep_a: Word,
    rep_b: Word,
}

impl SharedChainFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds two independently allocated equal DAGs on own RtHeap"
    )]
    fn build_binary_dag(heap: &mut RtHeap, depth: usize) -> Result<Word, RtError> {
        // SAFETY: All tuples belong exclusively to `heap`; previous handles are decremented once retained.
        unsafe {
            let mut cur = heap.alloc_tuple(&[Word::int(17), Word::int(42)])?;
            for _ in 1..depth {
                let next = heap.alloc_tuple(&[cur, cur])?;
                heap.dec_rc(cur)?;
                cur = next;
            }
            Ok(cur)
        }
    }

    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds two independently allocated equal DAGs on own RtHeap"
    )]
    fn new(n: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        // SAFETY: All tuples and arrays are allocated and released exclusively within `heap`.
        unsafe {
            let dag_a = Self::build_binary_dag(&mut heap, n)?;
            let dag_b = Self::build_binary_dag(&mut heap, n)?;
            assert_ne!(
                dag_a, dag_b,
                "independent equal binary DAG roots must have distinct addresses"
            );

            let row: Vec<Word> = (0..n as i64).map(Word::int).collect();
            let x_a = heap.alloc_array(&row)?;
            let x_b = heap.alloc_array(&row)?;
            assert_ne!(
                x_a, x_b,
                "independent repeated payload arrays must have distinct addresses"
            );
            let rep_a = heap.alloc_array(&vec![x_a; n])?;
            let rep_b = heap.alloc_array(&vec![x_b; n])?;
            heap.dec_rc(x_a)?;
            heap.dec_rc(x_b)?;
            Ok(Self {
                heap,
                dag_a,
                dag_b,
                rep_a,
                rep_b,
            })
        }
    }
}

impl Drop for SharedChainFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw DAG Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: All four root Words belong to `self.heap` and are released once on Drop.
        unsafe {
            for w in [self.dag_a, self.dag_b, self.rep_a, self.rep_b] {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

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
