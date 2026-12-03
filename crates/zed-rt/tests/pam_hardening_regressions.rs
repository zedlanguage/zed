//! PAM hardening regressions covering reentrant `&PamBody` soundness,
//! error/unwind leak freedom, `range_by` stored-key preservation, `PamBudget`
//! accounting, checked constructors, and missed-split subtree reuse.

use std::cmp::Ordering;
use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use zed_rt::{
    AugMonoid, Join3Policy, PamBudget, PamError, PamOrder, PamTree, RtError, RtHeap, SizeOnly,
    StdOrd, SumI64, Word, WordOrder,
};

type TestRes = Result<(), Box<dyn Error>>;

struct ShortExactIter {
    emitted: usize,
    actual: usize,
    claimed: usize,
}

impl Iterator for ShortExactIter {
    type Item = (i64, i64);
    fn next(&mut self) -> Option<Self::Item> {
        if self.emitted >= self.actual {
            return None;
        }
        self.emitted += 1;
        Some((self.emitted as i64, self.emitted as i64 * 10))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.claimed.saturating_sub(self.emitted);
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for ShortExactIter {}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TaggedKey {
    bucket: i64,
    tag_id: i64,
}

struct BucketOrd;
impl PamOrder<TaggedKey> for BucketOrd {
    fn cmp_keys(&self, a: &TaggedKey, b: &TaggedKey) -> Result<Ordering, PamError> {
        Ok(a.bucket.cmp(&b.bucket))
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct SumKeyTags;
impl AugMonoid<TaggedKey, i64> for SumKeyTags {
    type Summary = i64;
    fn identity() -> i64 {
        0
    }
    fn from_entry(k: &TaggedKey, v: &i64) -> i64 {
        k.tag_id + *v
    }
    fn combine(a: &i64, b: &i64) -> i64 {
        a + b
    }
}

struct UnwindOnNegMonoid;
impl AugMonoid<i64, i64> for UnwindOnNegMonoid {
    type Summary = i64;
    fn identity() -> i64 {
        0
    }
    fn from_entry(_k: &i64, v: &i64) -> i64 {
        if *v < 0 {
            resume_unwind(Box::new("simulated monoid unwind"))
        }
        *v
    }
    fn combine(a: &i64, b: &i64) -> i64 {
        a + b
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pam_reentrant_singleton_panic_safety_range_keys_and_checked_ctors() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // Reentrant share()/drop() on the EXACT singleton root inside PamOrder
        // and traversal callbacks while `&PamBody` is held (zero UB under Stacked/Tree Borrows).
        let singleton: PamTree<i64, i64, SumI64> = PamTree::singleton(10, 42)?;
        struct ReentrantOrd<'a>(&'a PamTree<i64, i64, SumI64>);
        impl PamOrder<i64> for ReentrantOrd<'_> {
            fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
                if let Ok(copy) = self.0.share() {
                    drop(copy);
                }
                Ok(a.cmp(b))
            }
        }
        let rord = ReentrantOrd(&singleton);
        assert_eq!(singleton.lookup_by(&rord, &10)?, Some(&42));
        assert_eq!(singleton.prefix_summary_by(&rord, &10)?, 42);
        assert_eq!(singleton.range_summary_by(&rord, &5, &15)?, 42);
        let kept = singleton.filter(|_, _| {
            if let Ok(c) = singleton.share() {
                drop(c);
            }
            true
        })?;
        assert_eq!(kept.summary(), 42);
        let mapped: PamTree<i64, i64, SumI64> = singleton.map_values(|_, v| {
            if let Ok(c) = singleton.share() {
                drop(c);
            }
            *v + 1
        })?;
        assert_eq!(mapped.summary(), 43);
        assert_eq!(
            singleton.map_reduce(
                |_, v| {
                    if let Ok(c) = singleton.share() {
                        drop(c);
                    }
                    *v
                },
                0,
                |a, b| a + b
            ),
            42
        );

        // Comparator Err in from_sorted_checked, short ExactSizeIterator,
        // unwinding M::from_entry in alloc_node, and unwinding combine/on_* in union/intersect/join3/map.
        struct FailCmp;
        impl PamOrder<i64> for FailCmp {
            fn cmp_keys(&self, _: &i64, _: &i64) -> Result<Ordering, PamError> {
                Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }))
            }
        }
        let mut b = PamBudget::new();
        let err_cmp: Result<PamTree<i64, i64, SumI64>, _> =
            PamTree::from_sorted_checked_by_budgeted(&FailCmp, [(1, 1), (2, 2)], &mut Some(&mut b));
        assert!(matches!(err_cmp, Err(PamError::KeyCompare(_))));
        assert_eq!(b.stats().live_nodes, 0);

        let short = ShortExactIter {
            emitted: 0,
            actual: 2,
            claimed: 6,
        };
        let err_short: Result<PamTree<i64, i64, SumI64>, _> =
            PamTree::from_sorted_budgeted(short, &mut Some(&mut b));
        assert_eq!(err_short.err(), Some(PamError::UnsortedInput));
        assert_eq!(b.stats().live_nodes, 0);

        // Short ExactSizeIterator hitting `BuildStep::TakeMid` exhaustion (claimed 3, actual 1).
        let short_mid = ShortExactIter {
            emitted: 0,
            actual: 1,
            claimed: 3,
        };
        let err_mid: Result<PamTree<i64, i64, SumI64>, _> =
            PamTree::from_sorted_budgeted(short_mid, &mut Some(&mut b));
        assert_eq!(err_mid.err(), Some(PamError::UnsortedInput));
        assert_eq!(b.stats().live_nodes, 0);

        let left_ok: PamTree<i64, i64, UnwindOnNegMonoid> =
            PamTree::singleton_budgeted(1, 5, &mut Some(&mut b))?;
        let right_ok: PamTree<i64, i64, UnwindOnNegMonoid> =
            PamTree::singleton_budgeted(3, 7, &mut Some(&mut b))?;
        let unwound_join = catch_unwind(AssertUnwindSafe(|| {
            let _ = PamTree::join_budgeted(left_ok, 2, -1, right_ok, &mut Some(&mut b));
        }));
        assert!(unwound_join.is_err());
        assert_eq!(b.stats().live_nodes, 0);

        let ta: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(1, 1), (2, 2), (3, 3), (4, 4)], &mut Some(&mut b))?;
        let tb: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(2, 20), (3, 30), (5, 50)], &mut Some(&mut b))?;
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = PamTree::union_with_by_budgeted(
                    &ta,
                    &tb,
                    &StdOrd,
                    |_, _, _| resume_unwind(Box::new("union unwind")),
                    &mut Some(&mut b),
                );
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _: Result<PamTree<i64, i64, SumI64>, _> = PamTree::intersect_with_by_budgeted(
                    &ta,
                    &tb,
                    &StdOrd,
                    |_, _, _| resume_unwind(Box::new("intersect unwind")),
                    &mut Some(&mut b),
                );
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _: Result<PamTree<i64, i64, SumI64>, _> = PamTree::join3_by_budgeted(
                    &ta,
                    &tb,
                    &StdOrd,
                    Join3Policy::outer_join(),
                    |_, _| resume_unwind(Box::new("left unwind")),
                    |_, _, _| resume_unwind(Box::new("both unwind")),
                    |_, _| resume_unwind(Box::new("right unwind")),
                    &mut Some(&mut b),
                );
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _: Result<PamTree<i64, i64, SumI64>, _> = ta.map_values_budgeted(
                    |_, _| -> i64 { resume_unwind(Box::new("map unwind")) },
                    &mut Some(&mut b),
                );
            }))
            .is_err()
        );
        ta.drop_budgeted(&mut b);
        tb.drop_budgeted(&mut b);
        assert_eq!(b.stats().live_nodes, 0);

        // range_by preserves exact stored key (coarse PamOrder summary parity + WordOrder live key).
        let coarse_entries = [
            (
                TaggedKey {
                    bucket: 1,
                    tag_id: 100,
                },
                1,
            ),
            (
                TaggedKey {
                    bucket: 2,
                    tag_id: 200,
                },
                2,
            ),
            (
                TaggedKey {
                    bucket: 3,
                    tag_id: 300,
                },
                3,
            ),
        ];
        let coarse_t: PamTree<TaggedKey, i64, SumKeyTags> =
            PamTree::from_sorted_checked_by(&BucketOrd, coarse_entries)?;
        let probe_lo = TaggedKey {
            bucket: 1,
            tag_id: -999,
        };
        let probe_hi = TaggedKey {
            bucket: 3,
            tag_id: -999,
        };
        let sliced = coarse_t.range_by(&BucketOrd, &probe_lo, &probe_hi)?;
        assert_eq!(
            sliced.summary(),
            coarse_t.range_summary_by(&BucketOrd, &probe_lo, &probe_hi)?
        );
        assert_eq!(sliced.summary(), 606);

        let mut heap = RtHeap::new();
        let k1 = heap.alloc_rope_str("alpha")?;
        let k2 = heap.alloc_rope_str("beta")?;
        let k3 = heap.alloc_rope_str("gamma")?;
        let w_tree: PamTree<Word, i64, SumI64> = {
            let ord = WordOrder::new(&heap);
            PamTree::from_sorted_checked_by(&ord, [(k1, 1), (k2, 2), (k3, 3)])?
        };
        let probe_a = heap.alloc_rope_str("alpha")?;
        let probe_g = heap.alloc_rope_str("gamma")?;
        let w_sub = {
            let ord = WordOrder::new(&heap);
            w_tree.range_by(&ord, &probe_a, &probe_g)?
        };
        heap.dec_rc(probe_a)?;
        heap.dec_rc(probe_g)?;
        // Stored keys must still point to original `k1..k3`, never freed `probe_a`/`probe_g`!
        let keys: Vec<String> = w_sub
            .iter()
            .map(|(w, _)| heap.rope_to_string(*w))
            .collect::<Result<_, _>>()?;
        assert_eq!(keys, vec!["alpha", "beta", "gamma"]);
        drop(w_sub);
        drop(w_tree);
        for w in [k1, k2, k3] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);

        // Unbudgeted tree dropped via drop_budgeted does not corrupt budget accounting.
        let mut b2 = PamBudget::new();
        let budgeted: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut b2))?;
        let unbudgeted: PamTree<i64, i64, SumI64> = PamTree::singleton(2, 2)?;
        unbudgeted.drop_budgeted(&mut b2);
        assert_eq!(b2.stats().live_nodes, 1);
        budgeted.drop_budgeted(&mut b2);
        assert_eq!(b2.stats().live_nodes, 0);

        // Checked join/join2/join_by/join2_by reject out-of-order & cmp errors with 0 leaks.
        let mut b3 = PamBudget::new();
        let lo_t: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(10, 10), (20, 20)], &mut Some(&mut b3))?;
        let hi_t: PamTree<i64, i64, SumI64> =
            PamTree::from_sorted_budgeted([(5, 5), (15, 15)], &mut Some(&mut b3))?;
        assert_eq!(
            PamTree::join2_budgeted(lo_t, hi_t, &mut Some(&mut b3)).err(),
            Some(PamError::UnsortedInput)
        );
        let jl1: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(10, 1, &mut Some(&mut b3))?;
        let jr1: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(20, 2, &mut Some(&mut b3))?;
        assert_eq!(
            PamTree::join_budgeted(jl1, 5, 0, jr1, &mut Some(&mut b3)).err(),
            Some(PamError::UnsortedInput)
        );
        let jl2: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(1, 1, &mut Some(&mut b3))?;
        let jr2: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(20, 2, &mut Some(&mut b3))?;
        assert_eq!(
            PamTree::join_budgeted(jl2, 25, 0, jr2, &mut Some(&mut b3)).err(),
            Some(PamError::UnsortedInput)
        );
        let jl3: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(1, 1, &mut Some(&mut b3))?;
        let jr3: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(20, 2, &mut Some(&mut b3))?;
        assert!(matches!(
            PamTree::join_by_budgeted(jl3, &FailCmp, 10, 0, jr3, &mut Some(&mut b3)),
            Err(PamError::KeyCompare(_))
        ));
        let jl4: PamTree<i64, i64, SumI64> = PamTree::singleton_budgeted(1, 1, &mut Some(&mut b3))?;
        let jr4: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(20, 2, &mut Some(&mut b3))?;
        assert!(matches!(
            PamTree::join2_by_budgeted(jl4, &FailCmp, jr4, &mut Some(&mut b3)),
            Err(PamError::KeyCompare(_))
        ));
        let j_ok: PamTree<i64, i64, SumI64> = PamTree::join_by(
            PamTree::singleton(1, 1)?,
            &StdOrd,
            2,
            2,
            PamTree::singleton(3, 3)?,
        )?;
        let j2_ok = PamTree::join2_by(j_ok, &StdOrd, PamTree::singleton(4, 4)?)?;
        assert_eq!(j2_ok.len(), 4);
        assert_eq!(b3.stats().live_nodes, 0);

        let full: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..16usize).map(|k| ((k as i64) * 2, k as i64)),
            &mut Some(&mut b3),
        )?;
        let full_hold = full.share()?;
        let allocs_before = b3.stats().total_allocs;
        let (lt_empty, mv_lo, gt_all) =
            full_hold
                .share()?
                .split_by_budgeted(&StdOrd, &-5, &mut Some(&mut b3))?;
        assert!(lt_empty.is_empty() && mv_lo.is_none() && gt_all.len() == 16);
        assert_eq!(b3.stats().total_allocs, allocs_before);
        let (lt_all, mv_hi, gt_empty) =
            full_hold
                .share()?
                .split_by_budgeted(&StdOrd, &999, &mut Some(&mut b3))?;
        assert!(lt_all.len() == 16 && mv_hi.is_none() && gt_empty.is_empty());
        assert_eq!(b3.stats().total_allocs, allocs_before);
        for t in [lt_empty, gt_all, lt_all, gt_empty, full_hold, full] {
            t.drop_budgeted(&mut b3);
        }
        assert_eq!(b3.stats().live_nodes, 0);

        // Unwind zero-leak guards across filter_raw, from_sorted_checked_raw, split_kv_owned,
        // split_kv_borrowed rejoin, join_by_budgeted, join2_by_budgeted, insert_by, remove_by.
        struct PanicAtKey(i64);
        impl PamOrder<i64> for PanicAtKey {
            fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
                if *a == self.0 || *b == self.0 {
                    resume_unwind(Box::new("cmp panic"));
                }
                Ok(a.cmp(b))
            }
        }
        struct PanicCloneVal(i64, bool);
        impl Clone for PanicCloneVal {
            fn clone(&self) -> Self {
                if self.1 {
                    resume_unwind(Box::new("clone panic"));
                }
                Self(self.0, self.1)
            }
        }
        fn assert_panics(f: impl FnOnce()) {
            assert!(catch_unwind(AssertUnwindSafe(f)).is_err());
        }
        let mut bu = PamBudget::new();
        let f_src: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..16i32).map(|k| (i64::from(k), i64::from(k))),
            &mut Some(&mut bu),
        )?;
        assert_panics(|| {
            let _ = f_src.filter_budgeted(
                |k, _| {
                    if *k == 12 {
                        resume_unwind(Box::new("pred panic"));
                    }
                    k % 2 == 0
                },
                &mut Some(&mut bu),
            );
        });
        f_src.drop_budgeted(&mut bu);

        let fc_src: PamTree<i64, PanicCloneVal, SizeOnly> = PamTree::from_sorted_budgeted(
            (0..12i32).map(|k| (i64::from(k), PanicCloneVal(i64::from(k), k == 6))),
            &mut Some(&mut bu),
        )?;
        assert_panics(|| {
            let _ = fc_src.filter_budgeted(|k, _| *k != 5, &mut Some(&mut bu));
        });
        let fc_shared = fc_src.share()?;
        assert_panics(|| {
            let _ = fc_shared
                .share()
                .ok()
                .map(|t| t.split_by_budgeted(&StdOrd, &5, &mut Some(&mut bu)));
        });
        fc_shared.drop_budgeted(&mut bu);
        fc_src.drop_budgeted(&mut bu);

        assert_panics(|| {
            let _ = PamTree::<i64, i64, SumI64>::from_sorted_checked_by_budgeted(
                &PanicAtKey(7),
                (0..12i32).map(|k| (i64::from(k), i64::from(k))),
                &mut Some(&mut bu),
            );
        });
        let sp_uniq: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..16i32).map(|k| (i64::from(k), i64::from(k))),
            &mut Some(&mut bu),
        )?;
        assert_panics(|| {
            let _ = sp_uniq.split_by_budgeted(&PanicAtKey(11), &11, &mut Some(&mut bu));
        });
        let sp_sh: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..16i32).map(|k| (i64::from(k), i64::from(k))),
            &mut Some(&mut bu),
        )?;
        let sp_hold = sp_sh.share()?;
        assert_panics(|| {
            let _ = sp_sh.split_by_budgeted(&PanicAtKey(11), &11, &mut Some(&mut bu));
        });
        sp_hold.drop_budgeted(&mut bu);
        let jl_p: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut bu))?;
        let jr_p: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(9, 9, &mut Some(&mut bu))?;
        assert_panics(|| {
            let _ = PamTree::join_by_budgeted(jl_p, &PanicAtKey(9), 5, 5, jr_p, &mut Some(&mut bu));
        });
        let jl_p2: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(1, 1, &mut Some(&mut bu))?;
        let jr_p2: PamTree<i64, i64, SumI64> =
            PamTree::singleton_budgeted(9, 9, &mut Some(&mut bu))?;
        assert_panics(|| {
            let _ = PamTree::join2_by_budgeted(jl_p2, &PanicAtKey(9), jr_p2, &mut Some(&mut bu));
        });
        let ins_p: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..8i32).map(|k| (i64::from(k), i64::from(k))),
            &mut Some(&mut bu),
        )?;
        assert_panics(|| {
            let _ = ins_p.insert_by_budgeted(&PanicAtKey(3), 3, 99, &mut Some(&mut bu));
        });
        let rem_p: PamTree<i64, i64, SumI64> = PamTree::from_sorted_budgeted(
            (0..8i32).map(|k| (i64::from(k), i64::from(k))),
            &mut Some(&mut bu),
        )?;
        assert_panics(|| {
            let _ = rem_p.remove_by_budgeted(&PanicAtKey(3), &3, &mut Some(&mut bu));
        });
        assert_eq!(bu.stats().live_nodes, 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RtHeap pam_seq APIs"
)]
fn pam_seq_concat_64x_doubling_overflow_returns_typed_error_with_zero_leaks() -> TestRes {
    // SAFETY: All Words passed to `RtHeap` are live objects allocated on `heap`
    // and released exactly once before `heap` drops.
    unsafe {
        let mut heap = RtHeap::new();
        let elem = heap.alloc_rope_str("dag-elem")?;
        let mut seq = heap.alloc_pam_seq(&[elem])?;
        heap.dec_rc(elem)?;

        let mut overflowed_step = None;
        for step in 1..=64usize {
            match heap.pam_seq_concat(seq, seq) {
                Ok(doubled) => {
                    heap.dec_rc(seq)?;
                    seq = doubled;
                }
                Err(RtError::OutOfMemory { .. }) => {
                    overflowed_step = Some(step);
                    break;
                }
                Err(other) => {
                    heap.dec_rc(seq)?;
                    return Err(Box::new(other));
                }
            }
        }
        assert_eq!(
            overflowed_step,
            Some(64),
            "expected typed OutOfMemory overflow on 64th doubling of singleton PamSeq"
        );
        assert_eq!(heap.pam_seq_len(seq)?, 1u64 << 63);
        heap.dec_rc(seq)?;
        assert_eq!(heap.live_objects(), 0);

        // Also cover empty/full/OOB/non-int/non-PamSeq/partial-sum-overflow and tight-budget OOM paths cleanly.
        let empty = heap.alloc_pam_seq(&[])?;
        assert_eq!(heap.pam_seq_len(empty)?, 0);
        assert_eq!(heap.pam_seq_range_sum_i64(empty, 0, 0)?, Some(0));
        assert!(heap.pam_seq_to_vec(empty)?.is_empty());
        let not_seq = Word::int(7);
        assert!(heap.pam_seq_len(not_seq).is_err());
        assert!(heap.pam_seq_get(not_seq, 0).is_err());
        assert!(heap.pam_seq_slice(not_seq, 0, 1).is_err());
        assert!(heap.pam_seq_range_sum_i64(not_seq, 0, 1).is_err());
        assert!(heap.pam_seq_to_vec(not_seq).is_err());
        assert!(heap.pam_seq_concat(not_seq, empty).is_err());
        assert!(heap.pam_seq_concat(empty, not_seq).is_err());
        let empty_sl = heap.pam_seq_slice(empty, 0, 0)?;
        heap.dec_rc(empty_sl)?;
        heap.dec_rc(empty)?;

        let ovf = heap.alloc_pam_seq(&[
            Word::int(i64::MAX),
            Word::int(i64::MAX),
            Word::int(1),
            Word::int(2),
        ])?;
        assert_eq!(heap.pam_seq_range_sum_i64(ovf, 0, 4)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(ovf, 0, 3)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(ovf, 0, 2)?, None);
        assert!(matches!(
            heap.pam_seq_get(ovf, 9),
            Err(RtError::OutOfBounds { index: 9, len: 4 })
        ));
        let full_sl = heap.pam_seq_slice(ovf, 0, 4)?;
        heap.dec_rc(full_sl)?;
        heap.dec_rc(ovf)?;

        let mixed = heap.alloc_pam_seq(&[Word::int(1), Word::bool(true), Word::int(2)])?;
        assert_eq!(heap.pam_seq_range_sum_i64(mixed, 0, 3)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(mixed, 0, 2)?, None);
        heap.dec_rc(mixed)?;
        assert_eq!(heap.live_objects(), 0);

        let items: Vec<Word> = (0..8).map(Word::int).collect();
        let mut saw_oom = false;
        let mut saw_ok = false;
        for limit in (64..=4096).step_by(64) {
            let mut h = RtHeap::with_memory_limit(limit);
            match h.alloc_pam_seq(&items) {
                Ok(seq) => {
                    match h.pam_seq_slice(seq, 2, 6) {
                        Ok(sl) => {
                            saw_ok = true;
                            h.dec_rc(sl)?;
                        }
                        Err(_) => saw_oom = true,
                    }
                    h.dec_rc(seq)?;
                }
                Err(_) => saw_oom = true,
            }
            assert_eq!(h.live_objects(), 0);
        }
        assert!(saw_oom && saw_ok);
        Ok(())
    }
}

#[test]
fn pam_split_interior_suffix_short_circuits_trailing_run_allocations() -> TestRes {
    // 1,023 even keys -> perfect balanced height-10 tree with root key 1022.
    let tree: PamTree<i64, i64, SizeOnly> =
        PamTree::from_sorted((0..1023usize).map(|i| (i as i64 * 2, i as i64)))?;

    // Out-of-range missed splits allocate zero nodes (whole tree retained in place).
    let mut b_oob = PamBudget::new();
    let (l_lo, v_lo, r_lo) =
        tree.share()?
            .split_by_budgeted(&StdOrd, &-1, &mut Some(&mut b_oob))?;
    assert!(l_lo.is_empty() && v_lo.is_none() && r_lo.len() == 1023);
    let (l_hi, v_hi, r_hi) =
        tree.share()?
            .split_by_budgeted(&StdOrd, &9999, &mut Some(&mut b_oob))?;
    assert!(l_hi.len() == 1023 && v_hi.is_none() && r_hi.is_empty());
    assert_eq!(
        b_oob.stats().total_allocs,
        0,
        "out-of-range missed splits must reuse the intact tree with zero node allocations"
    );
    drop((l_lo, r_lo, l_hi, r_hi));

    // Interior missed key `1021` descends left from root `1022`, then right 9 times
    // (`run_len == 9`, `last_dir == Greater`): trimming the intact trailing run skips ALL 9
    // left-side allocations (only the 1 right-side frame `1022` rebalances down depth-9 right
    // subtree = 9 allocs, strictly less than adjacent hit key `1020` which must also rebuild
    // its 8-node left spine = 17 allocs, and half of untrimmed 18 allocs).
    let mut b_hit_l = PamBudget::new();
    let (hl, hv, hr) = tree
        .share()?
        .split_by_budgeted(&StdOrd, &1020, &mut Some(&mut b_hit_l))?;
    assert_eq!(hv, Some(510));
    let hit_left_allocs = b_hit_l.stats().total_allocs;
    drop((hl, hr));

    let mut b_left = PamBudget::new();
    let (ll, vl, rl) = tree
        .share()?
        .split_by_budgeted(&StdOrd, &1021, &mut Some(&mut b_left))?;
    assert!(vl.is_none());
    assert_eq!(ll.len(), 511);
    assert_eq!(rl.len(), 512);
    assert_eq!(ll.check_invariants_by(&StdOrd), Ok(()));
    assert_eq!(rl.check_invariants_by(&StdOrd), Ok(()));
    let miss_left_allocs = b_left.stats().total_allocs;
    assert_eq!(
        miss_left_allocs, 9,
        "interior Greater-run suffix must reuse intact left subtree (9 right-rebalance allocs only)"
    );
    assert!(
        miss_left_allocs + 6 <= hit_left_allocs,
        "trimmed missed split ({miss_left_allocs}) must save >= 6 allocs vs adjacent hit ({hit_left_allocs})"
    );
    drop((ll, rl));

    // Symmetric interior missed key `1023` descends right from root `1022`, then left 9 times
    // (`run_len == 9`, `last_dir == Less`), saving all 9 right-side spine allocations vs hit `1024`.
    let mut b_hit_r = PamBudget::new();
    let (h2l, h2v, h2r) =
        tree.share()?
            .split_by_budgeted(&StdOrd, &1024, &mut Some(&mut b_hit_r))?;
    assert_eq!(h2v, Some(512));
    let hit_right_allocs = b_hit_r.stats().total_allocs;
    drop((h2l, h2r));

    let mut b_right = PamBudget::new();
    let (lr, vr, rr) = tree
        .share()?
        .split_by_budgeted(&StdOrd, &1023, &mut Some(&mut b_right))?;
    assert!(vr.is_none());
    assert_eq!(lr.len(), 512);
    assert_eq!(rr.len(), 511);
    assert_eq!(lr.check_invariants_by(&StdOrd), Ok(()));
    assert_eq!(rr.check_invariants_by(&StdOrd), Ok(()));
    let miss_right_allocs = b_right.stats().total_allocs;
    assert_eq!(
        miss_right_allocs, 9,
        "interior Less-run suffix must reuse intact right subtree (9 left-rebalance allocs only)"
    );
    assert!(
        miss_right_allocs + 6 <= hit_right_allocs,
        "trimmed missed split ({miss_right_allocs}) must save >= 6 allocs vs adjacent hit ({hit_right_allocs})"
    );
    drop((lr, rr));
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RtHeap PMap algebra and refcount release"
)]
fn pmap_trim_missed_avl_split_avoids_node_rebuilds_on_disjoint_and_interior_misses() -> TestRes {
    let mut heap = RtHeap::new();
    let even_entries: Vec<(Word, Word)> = (0..1023i64)
        .map(|i| (Word::int(i * 2), Word::int(i)))
        .collect();
    // SAFETY: All PMap words belong exclusively to `heap` and are released before returning.
    unsafe {
        let big = heap.alloc_pmap(&even_entries)?;

        // Out-of-range disjoint singletons (`-1` below min, `9999` above max):
        // `pmap_diff` and `pmap_intersect` allocate strictly 1 object (the PMap wrapper) and 0 PMapNodes.
        let lo_single = heap.alloc_pmap(&[(Word::int(-1), Word::int(0))])?;
        let hi_single = heap.alloc_pmap(&[(Word::int(9999), Word::int(0))])?;
        for disjoint in [lo_single, hi_single] {
            let allocs_before = heap.stats().total_allocs;
            let diff = heap.pmap_diff(big, disjoint)?;
            let diff_allocs = heap.stats().total_allocs - allocs_before;
            assert_eq!(
                diff_allocs, 1,
                "out-of-range disjoint pmap_diff must allocate only 1 PMap wrapper (0 PMapNodes)"
            );
            assert_eq!(heap.pmap_len(diff)?, 1023);

            let allocs_before = heap.stats().total_allocs;
            let inter = heap.pmap_intersect(big, disjoint)?;
            let inter_allocs = heap.stats().total_allocs - allocs_before;
            assert_eq!(
                inter_allocs, 1,
                "out-of-range disjoint pmap_intersect must allocate only 1 PMap wrapper (0 PMapNodes)"
            );
            assert_eq!(heap.pmap_len(inter)?, 0);

            heap.dec_rc(diff)?;
            heap.dec_rc(inter)?;
        }

        // Interior missed keys (`1021` vs adjacent hit `1020`, and `1023` vs adjacent hit `1024`)
        // on a height-10 AVL tree: `trim_missed_avl_split` skips rebuilding the 9-node trailing
        // monotonic spine, saving >= 6 PMapNode allocations compared to an untrimmed split/hit.
        for (miss_key, hit_key) in [(1021i64, 1020i64), (1023i64, 1024i64)] {
            let hit = heap.alloc_pmap(&[(Word::int(hit_key), Word::int(0))])?;
            let before_hit = heap.stats().total_allocs;
            let diff_hit = heap.pmap_diff(big, hit)?;
            let hit_allocs = heap.stats().total_allocs - before_hit;
            assert_eq!(heap.pmap_len(diff_hit)?, 1022);
            heap.dec_rc(diff_hit)?;
            heap.dec_rc(hit)?;

            let miss = heap.alloc_pmap(&[(Word::int(miss_key), Word::int(0))])?;
            let before_miss = heap.stats().total_allocs;
            let diff_miss = heap.pmap_diff(big, miss)?;
            let miss_allocs = heap.stats().total_allocs - before_miss;
            assert_eq!(heap.pmap_len(diff_miss)?, 1023);
            assert!(
                miss_allocs + 6 <= hit_allocs,
                "interior missed pmap_diff(pivot={miss_key}) allocated {miss_allocs} objects, expected >= 6 fewer than adjacent hit {hit_key} ({hit_allocs})"
            );
            heap.dec_rc(diff_miss)?;
            heap.dec_rc(miss)?;
        }

        heap.dec_rc(lo_single)?;
        heap.dec_rc(hi_single)?;
        heap.dec_rc(big)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
